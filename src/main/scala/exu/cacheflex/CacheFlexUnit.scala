// CacheFlex core-side execution: scalar CacheFlex instructions, WAY_MAP synchronisation with the L2 and the
// SPM/bridge port arbiter. All constants come from the generated CacheFlexParams (contracts registry).
package boom.exu

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import freechips.rocketchip.cacheflex._
import freechips.rocketchip.cacheflex.{CacheFlexParams => CP, CacheFlexFields => CF}
import boom.common._

/** Core <-> vector execution unit CacheFlex interface (part of OviWrapperCoreIO). */
class CacheFlexCoreIO(implicit p: Parameters) extends BoomBundle {
  val csr  = Flipped(new CacheFlexCsrIO)  // CSR state in, CSR updates out
  val mem  = new CacheFlexMemIO           // SPM aperture + coherent bridge port (to the tile bridge)
  val busy = Output(Bool())               // a CacheFlex operation is executing (watchdog pause)
  val tval = Output(UInt(64.W))           // full-XLEN tval of the most recent spm_fault
}

object CacheFlexAddr {
  def aperture(op: Int, way: UInt, set: UInt, byte: UInt = 0.U): UInt =
    (CP.SPM_APERTURE_BASE + (BigInt(op) << CP.AP_OP_SHIFT)).U(64.W) +
      (way.pad(64) << CP.AP_WAY_SHIFT) + (set.pad(64) << 6) + byte.pad(64)
  /** physical way holding logical rank `rank` of WAY_MAP (ascending way order) */
  def rankToWay(waymap: UInt, rank: UInt): UInt = {
    val n = CP.L2_WAYS
    val hits = (0 until n).map { w =>
      val before = if (w == 0) 0.U else PopCount(waymap(w - 1, 0))
      waymap(w) && before === rank
    }
    OHToUInt(hits)
  }
  def wayToRank(waymap: UInt, way: UInt): UInt =
    PopCount((waymap & (UIntToOH(way, CP.L2_WAYS) - 1.U))(CP.L2_WAYS - 1, 0))
  def setOf(off: UInt): UInt = off(15, 6)
  def rankOf(off: UInt): UInt = off(18, 16)
  /** span check over [off, off+span) (span is a power of two) */
  def checkAccess(ctl: UInt, base: UInt, bound: UInt, off: UInt, span: UInt): (Bool, UInt) = {
    val cap = PopCount(CF.waymap(ctl)).pad(64) << 16
    val end = off +& span
    val disabled = !CF.enabled(ctl)
    val misaligned = (off & (span - 1.U)) =/= 0.U
    val oob = off < base || end > bound || end > cap
    val code = Mux(disabled, CP.FAULT_DISABLED.U, Mux(misaligned, CP.FAULT_MISALIGNED.U, CP.FAULT_OUT_OF_BOUNDS.U))
    (disabled || misaligned || oob, code)
  }
  def inDram(addr: UInt, bytes: UInt): Bool =
    addr >= CP.DRAM_BASE.U && (addr +& bytes) <= (CP.DRAM_BASE + CP.DRAM_SIZE).U
}

/** Fixed-priority, one-transaction-at-a-time arbiter for the CacheFlex memory port. */
class CacheFlexPortArbiter(n: Int) extends Module {
  val io = IO(new Bundle {
    val in  = Flipped(Vec(n, new CacheFlexMemIO))
    val out = new CacheFlexMemIO
  })
  val busy  = RegInit(false.B)
  val owner = Reg(UInt(log2Ceil(n max 2).W))
  val sel   = PriorityEncoder(io.in.map(_.req.valid))
  io.out.req.valid := !busy && io.in.map(_.req.valid).reduce(_ || _)
  io.out.req.bits  := VecInit(io.in.map(_.req.bits))(sel)
  for ((c, i) <- io.in.zipWithIndex) {
    c.req.ready := !busy && sel === i.U && io.out.req.ready
    c.resp.valid := busy && owner === i.U && io.out.resp.valid
    c.resp.bits := io.out.resp.bits
  }
  io.out.resp.ready := busy && VecInit(io.in.map(_.resp.ready))(owner)
  when (io.out.req.fire)  { busy := true.B; owner := sel }
  when (io.out.resp.fire) { busy := false.B }
}

/**
 * Scalar CacheFlex instructions. One instruction at a time (they are all unique).
 * Responses: rd value on io.resp; precise spm_fault via io.xcpt (+ io.fault code, full tval).
 */
class CacheFlexUnit(implicit p: Parameters) extends BoomModule {
  val io = IO(new Bundle {
    val req  = Flipped(Decoupled(new FuncUnitReq(xLen)))
    val resp = Decoupled(new FuncUnitResp(xLen))
    val xcpt = Output(Valid(new Exception))
    val csr  = Flipped(new CacheFlexCsrIO)
    val mem  = new CacheFlexMemIO              // this unit's own port (after the sync FSM)
    val vec_mem = Flipped(new CacheFlexMemIO)  // vector SPM path (spm_ld/spm_st), arbitrated here
    val vec_conv = Input(new Bundle { val clean = Bool(); val dirty = Bool() })
    val synced = Output(Bool())                // L2 WAY_MAP/owner shadow is up to date
    val busy = Output(Bool())
    val tval = Output(UInt(64.W))
  })

  val arb = Module(new CacheFlexPortArbiter(3))  // 0: WAY_MAP sync, 1: scalar FSM, 2: vector path
  io.mem <> arb.io.out
  arb.io.in(2) <> io.vec_mem

  val ctl = io.csr.ctl
  val waymap = CF.waymap(ctl)
  val owner = CF.owner(ctl)

  // ------------------------------------------------------------------ WAY_MAP / owner shadow sync
  val shadowMap   = RegInit(0.U(CP.L2_WAYS.W))
  val shadowOwner = RegInit(0.U(CP.L2_OWNER_ID_BITS.W))
  val needSync = shadowMap =/= waymap || shadowOwner =/= owner
  val syncBusy = RegInit(false.B)
  val syncMap   = Reg(UInt(CP.L2_WAYS.W))
  val syncOwner = Reg(UInt(CP.L2_OWNER_ID_BITS.W))
  arb.io.in(0).req.valid := needSync && !syncBusy
  arb.io.in(0).req.bits.write := true.B
  arb.io.in(0).req.bits.addr := CacheFlexAddr.aperture(CP.AP_OP_WAYMAP, 0.U, 0.U)
  arb.io.in(0).req.bits.size := 3.U
  arb.io.in(0).req.bits.data := Cat(owner, waymap).pad(512)
  arb.io.in(0).req.bits.mask := 0xFF.U(64.W)
  arb.io.in(0).resp.ready := syncBusy
  when (arb.io.in(0).req.fire) { syncBusy := true.B; syncMap := waymap; syncOwner := owner }
  when (arb.io.in(0).resp.fire) { syncBusy := false.B; shadowMap := syncMap; shadowOwner := syncOwner }
  io.synced := !needSync && !syncBusy

  // ------------------------------------------------------------------ scalar FSM
  object S extends ChiselEnum {
    val sIdle, sCheck, sWaitSync, sConv, sConvWait, sRd, sRdWait, sWr, sWrWait,
        sDScan, sDScanWait, sDRead, sDReadWait, sDSpill, sDSpillWait, sDNextSet, sDClear, sDClearWait, sDNext,
        sFinish, sResp, sFault = Value
  }
  val state = RegInit(S.sIdle)
  val uop  = Reg(new MicroOp)
  val rs1  = Reg(UInt(xLen.W))
  val rs2  = Reg(UInt(xLen.W))
  val result = Reg(UInt(xLen.W))
  val faultCode = Reg(UInt(8.W))
  val faultTval = Reg(UInt(64.W))
  io.tval := faultTval   // stable while io.xcpt is valid (and afterwards, until the next fault)

  val f3 = uop.inst(14, 12)
  val isCustom1 = uop.inst(6, 0) === CP.SPM_CONFIG_OPCODE.U
  val isConfig  = isCustom1 && f3 === CP.SPM_CONFIG_FUNCT3.U
  val isAlloc   = isCustom1 && f3 === CP.SPM_ALLOCATE_FUNCT3.U
  val isDealloc = isCustom1 && f3 === CP.SPM_DEALLOCATE_FUNCT3.U
  val isCp      = !isCustom1 && f3 === CP.SPM_CP_FUNCT3.U
  val isWb      = !isCustom1 && f3 === CP.SPM_WB_FUNCT3.U

  // bridge operands: spm_cp rs1=reg_addr rs2=spm_off ; spm_wb rs1=spm_off rs2=reg_addr
  val spmOff  = Mux(isCp, rs2, rs1)
  val regAddr = Mux(isCp, rs1, rs2)
  val slotWay = CacheFlexAddr.rankToWay(waymap, CacheFlexAddr.rankOf(spmOff))
  val slotSet = CacheFlexAddr.setOf(spmOff)

  // dealloc sweep state
  val dMap      = Reg(UInt(CP.L2_WAYS.W))   // ways still to sweep
  val dWay      = Reg(UInt(log2Ceil(CP.L2_WAYS).W))
  val dSet      = Reg(UInt((log2Ceil(CP.L2_SETS)).W))
  val dPreserve = Reg(Bool())
  val dOrigMap  = Reg(UInt(CP.L2_WAYS.W))
  val line      = Reg(UInt(512.W))

  val port = arb.io.in(1)
  port.req.valid := false.B
  port.req.bits.write := false.B
  port.req.bits.addr := 0.U
  port.req.bits.size := 6.U
  port.req.bits.data := line
  port.req.bits.mask := ~0.U(64.W)
  port.resp.ready := false.B

  io.req.ready := state === S.sIdle
  io.resp.valid := state === S.sResp
  io.resp.bits := DontCare
  io.resp.bits.uop := uop
  io.resp.bits.data := result
  io.resp.bits.fflags.valid := false.B
  io.xcpt.valid := state === S.sFault
  io.xcpt.bits := DontCare
  io.xcpt.bits.uop := uop
  io.xcpt.bits.cause := CP.SPM_FAULT_CAUSE.U
  io.xcpt.bits.badvaddr := faultTval
  io.busy := state =/= S.sIdle

  io.csr.cfg_write.valid := false.B
  io.csr.cfg_write.bits.sel := rs1
  io.csr.cfg_write.bits.data := rs2
  io.csr.set_waymap.valid := false.B
  io.csr.set_waymap.bits := 0.U
  io.csr.set_fault.valid := state === S.sFault
  io.csr.set_fault.bits := faultCode
  io.csr.vlenb := (vLen / 8).U
  io.csr.xcpt_tval := faultTval
  io.csr.pending := Mux(state =/= S.sIdle, 1.U, 0.U)
  val convClean = WireDefault(false.B)
  val convDirty = WireDefault(false.B)
  val spill = WireDefault(false.B)
  io.csr.events := 0.U.asTypeOf(new CacheFlexEvents)
  io.csr.events.conv_clean := convClean || io.vec_conv.clean
  io.csr.events.conv_dirty := convDirty || io.vec_conv.dirty
  io.csr.events.spill := spill

  def fault(code: UInt, tval: UInt): Unit = {
    faultCode := code
    faultTval := tval
    state := S.sFault
  }

  when (io.req.fire) {
    uop := io.req.bits.uop
    rs1 := io.req.bits.rs1_data
    rs2 := io.req.bits.rs2_data
    result := 0.U
    state := S.sWaitSync
  }

  switch (state) {
    is (S.sWaitSync) {   // make sure the L2 has the current WAY_MAP/owner before touching SPM
      when (io.synced) { state := S.sCheck }
    }
    is (S.sCheck) {
      when (isConfig) {
        when (rs1 > CP.CFG_BACKING.U) {
          fault(CP.FAULT_BAD_SELECTOR.U, rs1)
        } .otherwise {
          io.csr.cfg_write.valid := true.B
          state := S.sFinish
        }
      } .elsewhen (isAlloc) {
        val bm = rs1
        val legal = bm =/= 0.U && bm < (1 << CP.L2_WAYS).U && (bm(CP.L2_WAYS - 1, 0) & waymap) === 0.U &&
                    CF.legalMap(bm(CP.L2_WAYS - 1, 0) | waymap)
        when (!legal) {
          fault(CP.FAULT_BITMAP_ILLEGAL.U, rs1)
        } .otherwise {
          val nm = bm(CP.L2_WAYS - 1, 0) | waymap
          io.csr.set_waymap.valid := true.B
          io.csr.set_waymap.bits := nm
          result := nm
          state := S.sFinish
        }
      } .elsewhen (isDealloc) {
        val bm = rs1(CP.L2_WAYS - 1, 0)
        val preserve = rs1(CP.DEALLOC_PRESERVE_BIT)
        val legal = bm =/= 0.U && (bm & ~waymap) === 0.U
        val span = PopCount(waymap).pad(64) << 16
        val backingOk = io.csr.backing =/= 0.U && CacheFlexAddr.inDram(io.csr.backing, span)
        when (!legal) {
          fault(CP.FAULT_DEALLOC_ILLEGAL.U, rs1)
        } .elsewhen (preserve && !backingOk) {
          fault(CP.FAULT_BACKING_INVALID.U, rs1)
        } .otherwise {
          dMap := bm
          dOrigMap := waymap
          dPreserve := preserve
          state := S.sDNext
        }
      } .otherwise { // spm_cp / spm_wb
        val (bad, code) = CacheFlexAddr.checkAccess(ctl, io.csr.base, io.csr.bound, spmOff, CP.BRIDGE_BYTES.U)
        val addrBad = (regAddr & (CP.BRIDGE_BYTES - 1).U) =/= 0.U || !CacheFlexAddr.inDram(regAddr, CP.BRIDGE_BYTES.U)
        when (bad) {
          fault(code, spmOff)
        } .elsewhen (addrBad) {
          fault(CP.FAULT_ADDR_INVALID.U, regAddr)
        } .otherwise {
          state := S.sConv
        }
      }
    }
    // ---------------- lazy first-touch conversion of the target slot
    is (S.sConv) {
      port.req.valid := true.B
      port.req.bits.write := false.B
      port.req.bits.addr := CacheFlexAddr.aperture(CP.AP_OP_CONVERT, slotWay, slotSet)
      port.req.bits.size := 3.U
      when (port.req.fire) { state := S.sConvWait }
    }
    is (S.sConvWait) {
      port.resp.ready := true.B
      when (port.resp.fire) {
        val r = port.resp.bits.data(1, 0)
        convClean := r === 1.U
        convDirty := r === 2.U
        state := S.sRd
      }
    }
    // ---------------- 64 B read: spm_cp reads regular memory, spm_wb reads the SPM slot
    is (S.sRd) {
      port.req.valid := true.B
      port.req.bits.write := false.B
      port.req.bits.addr := Mux(isCp, regAddr, CacheFlexAddr.aperture(CP.AP_OP_DATA, slotWay, slotSet))
      port.req.bits.size := 6.U
      when (port.req.fire) { state := S.sRdWait }
    }
    is (S.sRdWait) {
      port.resp.ready := true.B
      when (port.resp.fire) { line := port.resp.bits.data; state := S.sWr }
    }
    is (S.sWr) {
      port.req.valid := true.B
      port.req.bits.write := true.B
      port.req.bits.addr := Mux(isCp, CacheFlexAddr.aperture(CP.AP_OP_DATA, slotWay, slotSet), regAddr)
      port.req.bits.size := 6.U
      port.req.bits.data := line
      when (port.req.fire) { state := S.sWrWait }
    }
    is (S.sWrWait) {
      port.resp.ready := true.B
      when (port.resp.fire) { state := S.sResp }
    }
    // ---------------- spm_deallocate sweep, one returned way at a time (ascending)
    is (S.sDNext) {
      when (dMap === 0.U) {
        val nm = dOrigMap & ~rs1(CP.L2_WAYS - 1, 0)
        io.csr.set_waymap.valid := true.B
        io.csr.set_waymap.bits := nm
        result := nm
        state := S.sFinish
      } .otherwise {
        dWay := PriorityEncoder(dMap)
        dSet := 0.U
        state := Mux(dPreserve, S.sDScan, S.sDClear)
      }
    }
    is (S.sDScan) {
      port.req.valid := true.B
      port.req.bits.addr := CacheFlexAddr.aperture(CP.AP_OP_SCAN, dWay, dSet)
      port.req.bits.size := 3.U
      when (port.req.fire) { state := S.sDScanWait }
    }
    is (S.sDScanWait) {
      port.resp.ready := true.B
      when (port.resp.fire) {
        val d = port.resp.bits.data(63, 0)
        val found = d(63)
        val fSet = d(log2Ceil(CP.L2_SETS) - 1, 0)
        val fOwner = d(16 + CP.L2_OWNER_ID_BITS - 1, 16)
        when (!found) {
          state := S.sDClear
        } .elsewhen (fOwner =/= owner) {  // other owners' X slots are wiped, not spilled
          dSet := fSet
          state := Mux(fSet === (CP.L2_SETS - 1).U, S.sDClear, S.sDNextSet)
        } .otherwise {
          dSet := fSet
          state := S.sDRead
        }
      }
    }
    is (S.sDRead) {
      port.req.valid := true.B
      port.req.bits.addr := CacheFlexAddr.aperture(CP.AP_OP_DATA, dWay, dSet)
      port.req.bits.size := 6.U
      when (port.req.fire) { state := S.sDReadWait }
    }
    is (S.sDReadWait) {
      port.resp.ready := true.B
      when (port.resp.fire) { line := port.resp.bits.data; state := S.sDSpill }
    }
    is (S.sDSpill) {
      val rank = CacheFlexAddr.wayToRank(dOrigMap, dWay)
      port.req.valid := true.B
      port.req.bits.write := true.B
      port.req.bits.addr := io.csr.backing + (rank.pad(64) << 16) + (dSet.pad(64) << 6)
      port.req.bits.size := 6.U
      port.req.bits.data := line
      when (port.req.fire) { state := S.sDSpillWait }
    }
    is (S.sDSpillWait) {
      port.resp.ready := true.B
      when (port.resp.fire) {
        spill := true.B
        state := Mux(dSet === (CP.L2_SETS - 1).U, S.sDClear, S.sDNextSet)
      }
    }
    is (S.sDNextSet) {
      dSet := dSet + 1.U
      state := S.sDScan
    }
    is (S.sDClear) {
      port.req.valid := true.B
      port.req.bits.write := true.B
      port.req.bits.addr := CacheFlexAddr.aperture(CP.AP_OP_CLEAR_WAY, dWay, 0.U)
      port.req.bits.size := 3.U
      port.req.bits.mask := 0xFF.U
      when (port.req.fire) { state := S.sDClearWait }
    }
    is (S.sDClearWait) {
      port.resp.ready := true.B
      when (port.resp.fire) {
        dMap := dMap & ~UIntToOH(dWay, CP.L2_WAYS)
        state := S.sDNext
      }
    }
    // ---------------- completion
    is (S.sFinish) {   // wait for a WAY_MAP/owner change to reach the L2 before retiring
      when (io.synced && RegNext(io.synced)) { state := S.sResp }
    }
    is (S.sResp) {   // the vector writeback path has no back-pressure
      state := S.sIdle
    }
    is (S.sFault) {
      state := S.sIdle
    }
  }
}
