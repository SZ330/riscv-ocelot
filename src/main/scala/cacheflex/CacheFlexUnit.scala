//******************************************************************************
// CacheFlex unit (Stage-A, serialized): executes the 7 CacheFlex instructions next to the OVI wrapper.
//
//  * Architectural state: spm_ctl (EN, POLICY, set-only WARL WAY_MAP, OWNER_ID, sticky FAULT_CODE),
//    spm_base, spm_bound, spm_backing_ptr, RO spm_status and the 7 RO 64-bit event counters. They are
//    exposed to the CSRFile as "external CSRs" (reads return the value, writes pulse wen/wdata).
//  * spm_config / spm_allocate / spm_deallocate / spm_cp / spm_wb are unique + flush-on-commit, so they reach
//    this unit only when they are the single in-flight instruction (ROB empty, STQ drained) and nothing
//    younger can observe a stale state. They talk to the L2 through TileLink (core.io.cfmem -> tile adapter):
//    8-byte MMIO to the L2 CacheFlex control registers, 64-byte coherent Get/Put for the bridges.
//  * spm_ld / spm_st are dequeued from the OVI request queue only at the PNR (non-speculative). The unit
//    checks legality, lazily converts the touched slot(s) (L2 TOUCH command), then forwards the uop to the
//    VPU rewritten as a unit-stride vle<SEW>.v / vse<SEW>.v whose base address is the L2 SPM window address
//    of the slot (dedicated uncached SPM port on the L2: no tag match, no probes). vtype / vl / vstart / vm
//    are honoured by the VPU exactly as for a vector load/store.
//  * Faults are precise: spm_fault (cause 24, full 64-bit tval kept in io.csr.tval) or illegal-instruction,
//    raised with zero side effects (all checks happen before the first L2 command).
//******************************************************************************
package boom.cacheflex

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import freechips.rocketchip.rocket.{VConfig, ExtCSR, ExtCSRIO, Causes}

import boom.common._
import boom.exu._
import boom.util._
import boom.cacheflex.{CacheFlexParams => CFP}

class CacheFlexMemReq(implicit p: Parameters) extends BoomBundle
{
  val write  = Bool()
  val addr   = UInt(64.W)
  val lgSize = UInt(3.W)          // 3 = 8 B (MMIO), 6 = 64 B (bridge line)
  val data   = UInt(512.W)        // byte i of the transfer at bits [8i+7:8i]
}

class CacheFlexMemResp(implicit p: Parameters) extends BoomBundle
{
  val data   = UInt(512.W)
  val denied = Bool()
}

class CacheFlexMemIO(implicit p: Parameters) extends BoomBundle
{
  val req  = Decoupled(new CacheFlexMemReq)
  val resp = Flipped(Valid(new CacheFlexMemResp))
}

object CacheFlexCSRs
{
  // registry order: ctl, base, bound, backing, status, cnt_ld, cnt_st, cnt_cp, cnt_wb, conv_clean, conv_dirty, spills
  val ids: Seq[Int] = Seq(CFP.CSR_SPM_CTL, CFP.CSR_SPM_BASE, CFP.CSR_SPM_BOUND, CFP.CSR_SPM_BACKING_PTR,
    CFP.CSR_SPM_STATUS, CFP.CSR_SPM_CNT_LD, CFP.CSR_SPM_CNT_ST, CFP.CSR_SPM_CNT_CP, CFP.CSR_SPM_CNT_WB,
    CFP.CSR_SPM_CNT_CONV_CLEAN, CFP.CSR_SPM_CNT_CONV_DIRTY, CFP.CSR_SPM_CNT_DEALLOC_SPILLS)
  def ext: Seq[ExtCSR] = ids.map(id => ExtCSR(id, readOnly = id >= CFP.CSR_RO_FIRST))
}

/** CacheFlex <-> core interface (through OviWrapperCoreIO) */
class CacheFlexCoreIO(implicit p: Parameters) extends BoomBundle
{
  val csr   = Vec(CacheFlexCSRs.ids.size, Flipped(new ExtCSRIO))
  // retired spm_ld / spm_st / spm_cp / spm_wb this cycle (counted by the core at commit)
  val retire_ld = Input(UInt(4.W))
  val retire_st = Input(UInt(4.W))
  val retire_cp = Input(UInt(4.W))
  val retire_wb = Input(UInt(4.W))
  val busy  = Output(Bool())       // long-latency CacheFlex operation in progress (watchdog)
  val tval  = Output(UInt(64.W))   // full-XLEN mtval of the spm_fault being reported
  val mem   = new CacheFlexMemIO
}

class CacheFlexUnit(implicit p: Parameters) extends BoomModule
{
  val io = IO(new Bundle {
    val req     = Flipped(Decoupled(new FuncUnitReq(xLen)))   // a CacheFlex uop (rs1/rs2 read)
    val resp    = Decoupled(new FuncUnitResp(xLen))           // completion of a non-forwarded uop
    val xcpt    = Output(Valid(new Exception))                // exception of the completing uop (with resp)
    val vreq    = Decoupled(new FuncUnitReq(xLen))            // spm_ld / spm_st forwarded to the VPU
    val vconfig = Input(new VConfig())
    val core    = new CacheFlexCoreIO
  })

  val vlenb    = vLen / 8
  val slotB    = CFP.L2_LINE_BYTES
  val wayB     = CFP.L2_WAY_BYTES
  val nWays    = CFP.L2_WAYS
  val nSlots   = math.max(1, vlenb / slotB) // 64 B slots touched by one spm_ld/st
  val memBase  = boomParams.cacheFlexMemBase
  val memSize  = boomParams.cacheFlexMemSize
  def ctrl(off: Int): UInt = (CFP.L2_CTRL_BASE + off).U(64.W)

  // ------------------------------------------------------------------ architectural state
  val en        = RegInit(false.B)
  val policy    = RegInit(false.B)
  val wayMap    = RegInit(0.U(nWays.W))
  val owner     = RegInit(0.U(8.W))
  val faultCode = RegInit(0.U(8.W))
  val base      = RegInit(0.U(64.W))
  val bound     = RegInit(0.U(64.W))
  val backing   = RegInit(0.U(64.W))
  val cntLd, cntSt, cntCp, cntWb, cntConvClean, cntConvDirty, cntSpills = RegInit(0.U(64.W))
  val l2WayMap  = RegInit(0.U(nWays.W)) // what the L2 currently holds
  val l2Owner   = RegInit(0.U(8.W))

  // spm_ctl: EN[0] POLICY[1] WAY_MAP[15:8] OWNER_ID[23:16] FAULT_CODE[39:32]
  require(CFP.CTL_WAY_MAP_LSB == 8 && CFP.CTL_OWNER_ID_LSB == 16 && CFP.CTL_FAULT_CODE_LSB == 32)
  val ctlValue = Cat(faultCode, 0.U(8.W), owner, wayMap, 0.U(6.W), policy, en)
  val statusValue = Cat(CFP.SPM_ISA_VERSION.U(8.W), 0.U(8.W) /* pending */, wayMap, nWays.U(8.W), vlenb.U(8.W))
  val csrValues = Seq(ctlValue, base, bound, backing, statusValue, cntLd, cntSt, cntCp, cntWb,
                      cntConvClean, cntConvDirty, cntSpills)
  for ((c, v) <- io.core.csr zip csrValues) c.value := v

  // set-only WARL WAY_MAP: new bits are accepted only if the result keeps >= 1 normal cache way
  def warlWayMap(cur: UInt, req: UInt): UInt = {
    val add = req & ~cur
    Mux(add =/= 0.U && PopCount(cur | add) <= CFP.L2_MAX_SPM_WAYS.U, cur | add, cur)
  }
  def writeCtl(w: UInt): Unit = {
    en        := w(CFP.CTL_EN_LSB)
    policy    := w(CFP.CTL_POLICY_LSB)
    owner     := w(CFP.CTL_OWNER_ID_LSB + 7, CFP.CTL_OWNER_ID_LSB)
    faultCode := w(CFP.CTL_FAULT_CODE_LSB + 7, CFP.CTL_FAULT_CODE_LSB)
    wayMap    := warlWayMap(wayMap, w(CFP.CTL_WAY_MAP_LSB + nWays - 1, CFP.CTL_WAY_MAP_LSB))
  }
  // CSR writes (CSRFile pulses wen at the CSR instruction's commit; RO CSRs never get wen)
  when (io.core.csr(0).wen) { writeCtl(io.core.csr(0).wdata) }
  when (io.core.csr(1).wen) { base    := io.core.csr(1).wdata }
  when (io.core.csr(2).wen) { bound   := io.core.csr(2).wdata }
  when (io.core.csr(3).wen) { backing := io.core.csr(3).wdata }

  // retired-instruction counters (commit-time, so squashed / faulting instructions never count)
  cntLd := cntLd + io.core.retire_ld
  cntSt := cntSt + io.core.retire_st
  cntCp := cntCp + io.core.retire_cp
  cntWb := cntWb + io.core.retire_wb

  // ------------------------------------------------------------------ request decode
  object S extends ChiselEnum {
    val idle, syncWay, syncOwner, exec,
        allocW, deBack, deCmd, deRes, deWay,
        tCmd, tRes, bGet, bPut, vfwd, resp, fault = Value
  }
  val state = RegInit(S.idle)
  val req   = Reg(new FuncUnitReq(xLen))
  val memPending = RegInit(false.B) // request accepted by the adapter, waiting for its response

  val inst   = req.uop.inst
  val opc    = inst(6, 0)
  val f3     = inst(14, 12)
  val isMgmt = opc === CFP.OPC_SPM_CONFIG.U
  val isCfg  = isMgmt && f3 === CFP.F3_SPM_CONFIG.U
  val isAlloc= isMgmt && f3 === CFP.F3_SPM_ALLOCATE.U
  val isDe   = isMgmt && f3 === CFP.F3_SPM_DEALLOCATE.U
  val isLd   = !isMgmt && f3 === CFP.F3_SPM_LD.U
  val isSt   = !isMgmt && f3 === CFP.F3_SPM_ST.U
  val isCp   = !isMgmt && f3 === CFP.F3_SPM_CP.U
  val isWb   = !isMgmt && f3 === CFP.F3_SPM_WB.U
  val isVec  = isLd || isSt

  val result   = Reg(UInt(64.W))
  val fCause   = Reg(UInt(log2Ceil(Causes.all.max + 2).W))
  val fTval    = Reg(UInt(64.W))
  val slotIdx  = Reg(UInt(log2Ceil(nSlots + 1).W))
  val lineBuf  = Reg(UInt(512.W))
  io.core.tval := fTval

  // logical SPM offset -> physical (way, set) via the rank of the way in WAY_MAP
  def wayOfRank(rank: UInt): UInt = {
    val prefix = VecInit((0 until nWays).map(w => PopCount(wayMap & ((BigInt(1) << w) - 1).U(nWays.W))))
    PriorityEncoder(VecInit((0 until nWays).map(w => wayMap(w) && prefix(w) === rank)).asUInt)
  }
  def windowAddr(off: UInt): UInt = {
    val way = wayOfRank(off >> log2Ceil(wayB))
    CFP.SPM_WINDOW_BASE.U(64.W) + (way << log2Ceil(wayB)) + off(log2Ceil(wayB) - 1, 0)
  }
  def touchCmd(off: UInt): UInt = {
    val way = wayOfRank(off >> log2Ceil(wayB))
    val set = off(log2Ceil(wayB) - 1, log2Ceil(slotB))
    Cat(0.U(24.W), 0.U(8.W) /*aux*/, 0.U(6.W), set.pad(10), 0.U(5.W), way.pad(3), 0.U(4.W), CFP.CMD_TOUCH.U(4.W))
  }
  val capacity = (PopCount(wayMap) << log2Ceil(wayB)).asUInt

  // operands
  val spmOff  = Mux(isCp, req.rs2_data, req.rs1_data)          // ld/st/wb: rs1, cp: rs2
  val regAddr = Mux(isCp, req.rs1_data, req.rs2_data)          // cp: rs1, wb: rs2
  val span    = Mux(isVec, vlenb.U(64.W), slotB.U(64.W))
  val spanEnd = spmOff +& span
  val oob     = spmOff < base || spanEnd > bound || spanEnd > capacity

  // ------------------------------------------------------------------ L2 / memory requests
  io.core.mem.req.valid := false.B
  io.core.mem.req.bits.write  := false.B
  io.core.mem.req.bits.addr   := 0.U
  io.core.mem.req.bits.lgSize := 3.U
  io.core.mem.req.bits.data   := 0.U
  def memIssue(write: Boolean, addr: UInt, lgSize: Int, data: UInt): Unit = {
    io.core.mem.req.valid       := !memPending
    io.core.mem.req.bits.write  := write.B
    io.core.mem.req.bits.addr   := addr
    io.core.mem.req.bits.lgSize := lgSize.U
    io.core.mem.req.bits.data   := data
    when (io.core.mem.req.fire) { memPending := true.B }
  }
  val memDone = memPending && io.core.mem.resp.valid
  when (memDone) { memPending := false.B }

  // ------------------------------------------------------------------ outputs (defaults)
  io.req.ready  := false.B
  io.resp.valid := false.B
  io.resp.bits  := DontCare
  io.resp.bits.uop  := req.uop
  io.resp.bits.data := result
  io.resp.bits.predicated := false.B
  io.resp.bits.fflags.valid := false.B
  io.resp.bits.mxcpt.valid := false.B
  io.resp.bits.sfence.valid := false.B
  io.xcpt.valid := false.B
  io.xcpt.bits.uop := req.uop
  io.xcpt.bits.cause := fCause
  io.xcpt.bits.badvaddr := fTval
  io.vreq.valid := false.B
  io.vreq.bits  := req
  io.core.busy  := state =/= S.idle

  def raise(cause: UInt, tval: UInt, code: Int = 0): Unit = {
    fCause := cause
    fTval  := tval
    if (code != 0) faultCode := code.U
    state  := S.fault
  }
  val spmFault = CFP.SPM_FAULT_CAUSE.U
  val illegal  = Causes.illegal_instruction.U

  switch (state) {
    is (S.idle) {
      when (wayMap =/= l2WayMap) {
        state := S.syncWay
      } .elsewhen (owner =/= l2Owner) {
        state := S.syncOwner
      } .otherwise {
        io.req.ready := true.B
        when (io.req.fire) {
          req := io.req.bits
          slotIdx := 0.U
          state := S.exec
        }
      }
    }
    is (S.syncWay) {
      val v = wayMap
      memIssue(true, ctrl(CFP.CF_WAYMAP), 3, v)
      when (memDone) { l2WayMap := v; state := S.idle }
    }
    is (S.syncOwner) {
      val v = owner
      memIssue(true, ctrl(CFP.CF_OWNER), 3, v)
      when (memDone) { l2Owner := v; state := S.idle }
    }

    is (S.exec) {
      when (isCfg) {
        val sel  = req.rs1_data
        val data = req.rs2_data
        when (sel === CFP.SEL_SPM_CTL.U)          { result := ctlValue; writeCtl(data); state := S.resp }
        .elsewhen (sel === CFP.SEL_SPM_BASE.U)    { result := base;     base := data;   state := S.resp }
        .elsewhen (sel === CFP.SEL_SPM_BOUND.U)   { result := bound;    bound := data;  state := S.resp }
        .elsewhen (sel === CFP.SEL_SPM_BACKING_PTR.U) { result := backing; backing := data; state := S.resp }
        .otherwise { raise(illegal, 0.U) }
      } .elsewhen (isAlloc) {
        val m = req.rs1_data
        val legal = m =/= 0.U && (m >> nWays) === 0.U && (m(nWays - 1, 0) & wayMap) === 0.U &&
                    PopCount(wayMap | m(nWays - 1, 0)) <= CFP.L2_MAX_SPM_WAYS.U
        when (!legal) {
          raise(spmFault, m, CFP.FAULT_ILLEGAL_BITMAP)
        } .otherwise {
          wayMap := wayMap | m(nWays - 1, 0)
          result := wayMap | m(nWays - 1, 0)
          state  := S.allocW // L2 sees the new WAY_MAP before the instruction completes
        }
      } .elsewhen (isDe) {
        val a = req.rs1_data
        val m = a(nWays - 1, 0)
        val preserve = a(CFP.DEALLOC_PRESERVE_BIT)
        require(CFP.DEALLOC_PRESERVE_BIT == nWays, "dealloc operand layout: way mask [7:0], preserve [8]")
        val legal = m =/= 0.U && (a >> (CFP.DEALLOC_PRESERVE_BIT + 1)) === 0.U && (m & ~wayMap) === 0.U
        val backEnd = backing +& capacity
        val backOk = backing =/= 0.U && backing(log2Ceil(slotB) - 1, 0) === 0.U &&
                     backing >= memBase.U && backEnd <= (memBase + memSize).U
        when (!legal) {
          raise(spmFault, a, CFP.FAULT_ILLEGAL_BITMAP)
        } .elsewhen (preserve && !backOk) {
          raise(spmFault, backing, CFP.FAULT_BACKING_INVALID)
        } .otherwise {
          state := Mux(preserve, S.deBack, S.deCmd)
        }
      } .otherwise {
        // data instructions: spm_ld / spm_st / spm_cp / spm_wb
        val vill = io.vconfig.vtype.vill
        val vmV0 = isLd && !inst(25) && inst(11, 7) === 0.U
        val misAddr = (isCp || isWb) && regAddr(log2Ceil(slotB) - 1, 0) =/= 0.U
        val misOff  = Mux(isVec, spmOff(log2Ceil(vlenb) - 1, 0) =/= 0.U, spmOff(log2Ceil(slotB) - 1, 0) =/= 0.U)
        when (isVec && (vill || vmV0)) {
          raise(illegal, 0.U)
        } .elsewhen (!en) {
          raise(spmFault, spmOff, CFP.FAULT_NOT_ENABLED)
        } .elsewhen (misOff) {
          raise(spmFault, spmOff, CFP.FAULT_MISALIGNED)
        } .elsewhen (misAddr) {
          raise(spmFault, regAddr, CFP.FAULT_MISALIGNED)
        } .elsewhen (oob) {
          raise(spmFault, spmOff, CFP.FAULT_OUT_OF_BOUNDS)
        } .otherwise {
          state := S.tCmd
        }
      }
    }

    // ---------------------------------------------------------------- spm_allocate
    is (S.allocW) {
      memIssue(true, ctrl(CFP.CF_WAYMAP), 3, wayMap)
      when (memDone) { l2WayMap := wayMap; state := S.resp }
    }

    // ---------------------------------------------------------------- spm_deallocate
    is (S.deBack) {
      memIssue(true, ctrl(CFP.CF_BACKING), 3, backing)
      when (memDone) { state := S.deCmd }
    }
    is (S.deCmd) {
      val a = req.rs1_data
      val op = Mux(a(CFP.DEALLOC_PRESERVE_BIT), CFP.CMD_DEALLOC_PRESERVE.U(4.W), CFP.CMD_DEALLOC_DISCARD.U(4.W))
      memIssue(true, ctrl(CFP.CF_CMD), 3, Cat(a(nWays - 1, 0), 0.U(28.W), op)) // aux = way mask in [39:32]
      when (memDone) { state := S.deRes }
    }
    is (S.deRes) {
      memIssue(false, ctrl(CFP.CF_RESULT), 3, 0.U)
      when (memDone) {
        val n = io.core.mem.resp.bits.data(63, 0)
        result := n
        cntSpills := cntSpills + n
        wayMap := wayMap & ~req.rs1_data(nWays - 1, 0)
        state := S.deWay
      }
    }
    is (S.deWay) {
      memIssue(true, ctrl(CFP.CF_WAYMAP), 3, wayMap)
      when (memDone) { l2WayMap := wayMap; state := S.resp }
    }

    // ---------------------------------------------------------------- lazy conversion (TOUCH)
    is (S.tCmd) {
      val off = (spmOff & ~((slotB - 1).U(64.W))) + (slotIdx << log2Ceil(slotB))
      memIssue(true, ctrl(CFP.CF_CMD), 3, touchCmd(off))
      when (memDone) { state := S.tRes }
    }
    is (S.tRes) {
      memIssue(false, ctrl(CFP.CF_RESULT), 3, 0.U)
      when (memDone) {
        val r = io.core.mem.resp.bits.data(1, 0)
        when (r === 1.U) { cntConvClean := cntConvClean + 1.U }
        when (r === 2.U) { cntConvDirty := cntConvDirty + 1.U }
        val last = slotIdx === (Mux(isVec, nSlots.U, 1.U) - 1.U)
        slotIdx := slotIdx + 1.U
        when (!last) {
          state := S.tCmd
        } .elsewhen (isVec) {
          state := S.vfwd
        } .otherwise {
          state := S.bGet
        }
      }
    }

    // ---------------------------------------------------------------- spm_cp / spm_wb (64 B)
    is (S.bGet) {
      memIssue(false, Mux(isCp, regAddr, windowAddr(spmOff)), 6, 0.U)
      when (memDone) { lineBuf := io.core.mem.resp.bits.data; state := S.bPut }
    }
    is (S.bPut) {
      memIssue(true, Mux(isCp, windowAddr(spmOff), regAddr), 6, lineBuf)
      when (memDone) { result := 0.U; state := S.resp }
    }

    // ---------------------------------------------------------------- spm_ld / spm_st -> VPU
    is (S.vfwd) {
      val sew = io.vconfig.vtype.vsew
      val width = MuxLookup(sew, 0.U(3.W), Seq(0.U -> 0.U(3.W), 1.U -> 5.U(3.W), 2.U -> 6.U(3.W), 3.U -> 7.U(3.W)))
      val newOpc = Mux(isLd, 0x07.U(7.W), 0x27.U(7.W))
      io.vreq.valid := true.B
      io.vreq.bits.uop.inst := Cat(inst(31, 15), width, inst(11, 7), newOpc)
      io.vreq.bits.rs1_data := windowAddr(spmOff)
      when (io.vreq.fire) { state := S.idle }
    }

    is (S.resp) {
      io.resp.valid := true.B
      when (io.resp.fire) { state := S.idle }
    }
    is (S.fault) {
      io.resp.valid := true.B
      io.xcpt.valid := io.resp.valid
      when (io.resp.fire) { state := S.idle }
    }
  }

  // debug trace (printed only with +verbose)
  val prevState = RegNext(state)
  when (state =/= prevState) { printf("CFU: state %d -> %d inst=%x rs1=%x rs2=%x\n", prevState.asUInt, state.asUInt, inst, req.rs1_data, req.rs2_data) }
  when (io.core.mem.req.fire) { printf("CFU: mem req w=%d addr=%x sz=%d data=%x\n", io.core.mem.req.bits.write, io.core.mem.req.bits.addr, io.core.mem.req.bits.lgSize, io.core.mem.req.bits.data(63,0)) }
  when (memDone) { printf("CFU: mem resp data=%x denied=%d\n", io.core.mem.resp.bits.data(63,0), io.core.mem.resp.bits.denied) }
  when (io.req.fire) { printf("CFU: accept rob=%d inst=%x\n", io.req.bits.uop.rob_idx, io.req.bits.uop.inst) }
  when (io.resp.fire) { printf("CFU: resp rob=%d xcpt=%d\n", io.resp.bits.uop.rob_idx, io.xcpt.valid) }

  when (io.core.mem.resp.valid && memPending) {
    assert(!io.core.mem.resp.bits.denied, "CacheFlex: L2 / memory request denied")
  }
}

/**
 * Tile-side adapter: CacheFlexMemIO -> TileLink-UL client (one transaction at a time).
 */
class CacheFlexTLAdapter(edge: freechips.rocketchip.tilelink.TLEdgeOut)(implicit p: Parameters) extends Module
{
  import freechips.rocketchip.tilelink._
  val io = IO(new Bundle {
    val cf = Flipped(new CacheFlexMemIO)
    val a  = Decoupled(new TLBundleA(edge.bundle))
    val d  = Flipped(Decoupled(new TLBundleD(edge.bundle)))
  })
  val beatBytes = edge.manager.beatBytes
  val lgBeat    = log2Ceil(beatBytes)
  val maxBeats  = 64 / beatBytes
  require(beatBytes <= 64)

  val busy   = RegInit(false.B)
  val sendA  = RegInit(false.B)
  val r      = Reg(new CacheFlexMemReq)
  val aBeat  = Reg(UInt(log2Ceil(maxBeats + 1).W))
  val dBeat  = Reg(UInt(log2Ceil(maxBeats + 1).W))
  val rdata  = Reg(Vec(maxBeats, UInt((8 * beatBytes).W)))
  val denied = Reg(Bool())
  val nBeats = Mux(r.lgSize > lgBeat.U, (1.U << (r.lgSize - lgBeat.U)), 1.U)
  // byte lane of a sub-beat transfer inside the beat
  val laneOff = if (beatBytes > 1) r.addr(lgBeat - 1, 0) else 0.U

  io.cf.req.ready := !busy
  when (io.cf.req.fire) {
    r := io.cf.req.bits
    busy := true.B; sendA := true.B
    aBeat := 0.U; dBeat := 0.U; denied := false.B
  }

  val dataBeats = VecInit((0 until maxBeats).map(i => r.data(8 * beatBytes * (i + 1) - 1, 8 * beatBytes * i)))
  val subData   = (r.data(63, 0) << (laneOff << 3))(8 * beatBytes - 1, 0)
  val beatData  = Mux(r.lgSize >= lgBeat.U, dataBeats(aBeat), subData)
  val addr      = r.addr(edge.bundle.addressBits - 1, 0)
  val getA      = edge.Get(0.U, addr, r.lgSize)._2
  val putA      = edge.Put(0.U, addr, r.lgSize, beatData)._2
  io.a.valid := busy && sendA
  io.a.bits  := Mux(r.write, putA, getA)
  when (io.a.fire) {
    aBeat := aBeat + 1.U
    when (!r.write || aBeat === nBeats - 1.U) { sendA := false.B }
  }

  io.d.ready := busy
  val respBeats = Mux(r.write, 1.U, nBeats)
  io.cf.resp.valid := false.B
  io.cf.resp.bits.denied := denied || (io.d.valid && io.d.bits.denied)
  val subResp = (io.d.bits.data >> (laneOff << 3))(63, 0)
  io.cf.resp.bits.data := Mux(r.lgSize === 6.U,
    Cat((0 until maxBeats).reverse.map(i => if (i == maxBeats - 1) io.d.bits.data else rdata(i))) ,
    subResp)
  // A manager may acknowledge a Put before the last A beat was sent (e.g. an L2 hit): complete only when the
  // whole A burst is out AND the response arrived, otherwise the burst would be abandoned mid-way and lock
  // the tile crossbar.
  val dDone = RegInit(false.B)
  val dLast = io.d.fire && dBeat === respBeats - 1.U
  when (io.cf.req.fire) { dDone := false.B }
  when (io.d.fire) {
    when (io.d.bits.denied) { denied := true.B }
    rdata(dBeat) := io.d.bits.data
    dBeat := dBeat + 1.U
    when (dLast) { dDone := true.B }
  }
  val aDoneNow = !sendA || (io.a.fire && (!r.write || aBeat === nBeats - 1.U))
  when (busy && (dDone || dLast) && aDoneNow) {
    io.cf.resp.valid := true.B
    busy := false.B
  }
}
