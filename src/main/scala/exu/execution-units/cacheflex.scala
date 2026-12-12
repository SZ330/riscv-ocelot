// CacheFlex execution unit (specs/MICROARCH_RTL_SPEC.md §3, specs/ISA_ABI_SPEC.md).
//
// All seven CacheFlex instructions are decoded as unique uops (uopCF) and reach this unit through the vector issue
// path only once they are the (non-speculative) ROB head with an empty store queue: execution is serialized and
// stall-at-commit. Every legality / fault check runs before any side effect; a faulting instruction leaves no
// architectural state behind except the trap CSRs and the sticky spm_ctl fault flag. Retired-instruction counters
// increment at ROB commit; conversion / spill counters increment when the (no longer squashable) instruction
// performs them.
//
// spm_ld / spm_st are executed by the Ocelot VPU as unit-stride vle<SEW>.v / vse<SEW>.v (LMUL = 1) whose memory
// packets the OviWrapper answers from / collects into the SPM span buffer; this unit moves that buffer between the
// L2 SPM slots (direct BankedStore port) and the OviWrapper. All numbers come from cacheflex.CacheFlexParams.

package boom.exu

import chisel3._
import chisel3.util._

import org.chipsalliance.cde.config.Parameters
import freechips.rocketchip.rocket.{VConfig, Causes}
import freechips.rocketchip.tile.{CacheFlexKey, CacheFlexL2Port, CacheFlexL2Cmd => L2Cmd, CacheFlexConv => Conv}

import boom.common._

import cacheflex.{CacheFlexParams => CF}

class CacheFlexCsrIO(implicit p: Parameters) extends BoomBundle
{
  val rdata = Output(Vec(CF.CSRS.size, UInt(xLen.W))) // indexed like CF.CSRS
  val wen   = Input(Vec(CF.CSRS.size, Bool()))
  val wdata = Input(UInt(xLen.W))
}

/** SPM span transfer between the CacheFlex unit and the OviWrapper (spm_ld / spm_st only). */
class CacheFlexVecIO(implicit p: Parameters) extends BoomBundle
{
  val vlenb = vLen / 8
  val active  = Output(Bool())                       // the VPU request being issued is an SPM access
  val vl      = Output(UInt(log2Up(maxVLMax + 1).W)) // effective vl (LMUL = 1)
  val ld_data = Output(UInt(vLen.W))                 // spm_ld: the span, byte i at bits [8i+7:8i]
  val st      = Flipped(Valid(new Bundle {           // spm_st: all store packets collected
    val data = UInt(vLen.W)
    val mask = UInt((vLen/8).W)
  }))
  val st_done = Output(Bool())                       // spm_st: the span is in the L2 (memop sync end)
}

class CacheFlexUnit(memBase: BigInt, memSize: BigInt)(implicit p: Parameters) extends BoomModule
{
  val cfg = p(CacheFlexKey).get
  val io = IO(new Bundle {
    val req  = Flipped(Decoupled(new FuncUnitReq(xLen)))
    val resp = Decoupled(new FuncUnitResp(xLen))
    val xcpt = Output(Valid(new Exception))
    val tval = Output(UInt(xLen.W))     // full-XLEN tval of the last spm_fault (cause 24)
    val busy = Output(Bool())

    val vconfig = Input(new VConfig())
    val vstart  = Input(UInt(log2Ceil(vLen+1).W))
    val commit_valid   = Input(Vec(coreWidth, Bool()))
    val commit_rob_idx = Input(Vec(coreWidth, UInt(robAddrSz.W)))
    val exception = Input(Bool())

    val csr = new CacheFlexCsrIO
    val l2  = new CacheFlexL2Port(cfg)

    // spm_ld / spm_st through the VPU
    val vreq  = Decoupled(new FuncUnitReq(xLen))
    val vec   = new CacheFlexVecIO
    val vdone = Input(Valid(UInt(robAddrSz.W))) // VPU completion of the issued spm_ld/st (bits = rob_idx)
    val vxcpt = Input(Bool())                   // ... and it raised an exception
  })

  val vlenb    = vLen / 8
  val slotB    = CF.SPM_SLOT_BYTES
  val nSlots   = if (vlenb > slotB) vlenb / slotB else 1 // slots covered by one spm_ld/st span
  val wayShift = log2Ceil(CF.L2_WAY_BYTES)
  val nWays    = CF.L2_WAYS
  require(CF.profileForVlen(vLen).spanBytes == vlenb && CF.profileForVlen(vLen).slotsPerAccess == nSlots)

  def fld(f: CF.Field, v: UInt): UInt = v(f.msb, f.lsb)

  // ---------------------------------------------------------------------------------------------
  // Architectural state
  val ctl_enable  = RegInit(false.B)
  val ctl_policy  = RegInit(0.U(CF.SPM_CTL_POLICY.width.W))
  val way_map     = RegInit(0.U(nWays.W))
  val ctl_owner   = RegInit(0.U(CF.SPM_CTL_OWNER_ID.width.W))
  val ctl_flags   = RegInit(0.U(CF.SPM_CTL_FAULT_FLAGS.width.W))
  val spm_base    = RegInit(0.U(xLen.W))
  val spm_bound   = RegInit(0.U(xLen.W))
  val spm_backing = RegInit(0.U(xLen.W))
  val cnt = Seq.fill(CF.COUNTERS.size)(RegInit(0.U(64.W)))
  def cntIdx(name: String): Int = CF.COUNTERS.indexWhere(_.name == name)
  val CNT_LD = cntIdx("spm_cnt_ld"); val CNT_ST = cntIdx("spm_cnt_st")
  val CNT_CP = cntIdx("spm_cnt_cp"); val CNT_WB = cntIdx("spm_cnt_wb")
  val CNT_CC = cntIdx("spm_cnt_conv_clean"); val CNT_CD = cntIdx("spm_cnt_conv_dirty")
  val CNT_SP = cntIdx("spm_cnt_dealloc_spills")

  val spm_ctl = Wire(UInt(xLen.W))
  spm_ctl := (ctl_flags << CF.SPM_CTL_FAULT_FLAGS.lsb) | (ctl_owner << CF.SPM_CTL_OWNER_ID.lsb) |
             (way_map << CF.SPM_CTL_WAY_MAP.lsb) | (ctl_policy << CF.SPM_CTL_POLICY.lsb) |
             (ctl_enable.asUInt << CF.SPM_CTL_ENABLE.lsb)
  val spm_status = ((CF.SPM_ISA_VERSION.U << CF.SPM_STATUS_ISA_VERSION.lsb) |
                    (way_map << CF.SPM_STATUS_WAY_MAP.lsb) | (nWays.U << CF.SPM_STATUS_NWAYS.lsb) |
                    (vlenb.U << CF.SPM_STATUS_VLENB.lsb)).pad(xLen) // pending bridge ops: always 0 (serialized)

  // WAY_MAP set-only WARL: new bits are taken only if the resulting map stays legal
  def wayMapAfterWrite(req: UInt): UInt = {
    val n = way_map | req
    Mux(PopCount(n) > CF.L2_MAX_SPM_WAYS.U, way_map, n)
  }
  // a write of spm_ctl (CSR write or spm_config selector 0)
  def writeCtl(w: UInt): Unit = {
    ctl_enable := fld(CF.SPM_CTL_ENABLE, w).asBool
    ctl_policy := fld(CF.SPM_CTL_POLICY, w)
    ctl_owner  := fld(CF.SPM_CTL_OWNER_ID, w)
    way_map    := wayMapAfterWrite(fld(CF.SPM_CTL_WAY_MAP, w))
    ctl_flags  := ctl_flags & fld(CF.SPM_CTL_FAULT_FLAGS, w)
  }
  def writeSel(sel: UInt, w: UInt): Unit = {
    switch (sel) {
      is (CF.SPM_CONFIG_SEL_SPM_CTL.U)         { writeCtl(w) }
      is (CF.SPM_CONFIG_SEL_SPM_BASE.U)        { spm_base := w }
      is (CF.SPM_CONFIG_SEL_SPM_BOUND.U)       { spm_bound := w }
      is (CF.SPM_CONFIG_SEL_SPM_BACKING_PTR.U) { spm_backing := w }
    }
  }

  // CSR file view
  for ((c, i) <- CF.CSRS.zipWithIndex) {
    io.csr.rdata(i) := (c.address match {
      case CF.CSR_SPM_CTL         => spm_ctl
      case CF.CSR_SPM_BASE        => spm_base
      case CF.CSR_SPM_BOUND       => spm_bound
      case CF.CSR_SPM_BACKING_PTR => spm_backing
      case CF.CSR_SPM_STATUS      => spm_status
      case a => cnt(CF.COUNTERS.indexWhere(_.csr == a))
    })
    c.address match {
      case CF.CSR_SPM_CTL         => when (io.csr.wen(i)) { writeCtl(io.csr.wdata) }
      case CF.CSR_SPM_BASE        => when (io.csr.wen(i)) { spm_base := io.csr.wdata }
      case CF.CSR_SPM_BOUND       => when (io.csr.wen(i)) { spm_bound := io.csr.wdata }
      case CF.CSR_SPM_BACKING_PTR => when (io.csr.wen(i)) { spm_backing := io.csr.wdata }
      case _ => // read-only (writes trap in the CSR file)
    }
  }

  // ---------------------------------------------------------------------------------------------
  // Instruction state
  val s_idle :: s_exec :: s_l2req :: s_l2wait :: s_vissue :: s_vstore :: s_vwait :: s_resp :: Nil = Enum(8)
  val state = RegInit(s_idle)
  val uop   = Reg(new MicroOp())
  val rs1   = Reg(UInt(xLen.W))
  val rs2   = Reg(UInt(xLen.W))
  val rd    = Reg(UInt(xLen.W))
  val xc_valid = Reg(Bool())
  val xc_cause = Reg(UInt(5.W))
  val tval     = RegInit(0.U(xLen.W))
  io.tval := tval

  val inst   = uop.inst
  val opc    = inst(6, 0)
  val funct3 = inst(14, 12)
  val isC0   = opc === CF.OPCODE_CUSTOM_0.U
  val isC1   = opc === CF.OPCODE_CUSTOM_1.U
  val isLd   = isC0 && funct3 === CF.SPM_LD_FUNCT3.U
  val isSt   = isC0 && funct3 === CF.SPM_ST_FUNCT3.U
  val isCp   = isC0 && funct3 === CF.SPM_CP_FUNCT3.U
  val isWb   = isC0 && funct3 === CF.SPM_WB_FUNCT3.U
  val isCfg  = isC1 && funct3 === CF.SPM_CONFIG_FUNCT3.U
  val isAlc  = isC1 && funct3 === CF.SPM_ALLOCATE_FUNCT3.U
  val isDal  = isC1 && funct3 === CF.SPM_DEALLOCATE_FUNCT3.U
  val vm     = inst(CF.VM_BIT)
  val vd     = inst(11, 7)

  // spm_off / reg_addr per instruction
  val spmOff  = Mux(isCp, rs2, rs1)
  val regAddr = Mux(isCp, rs1, rs2)
  val span    = Mux(isLd || isSt, vlenb.U, CF.BRIDGE_BYTES.U)
  val spanEnd = spmOff +& span
  val spmSize = PopCount(way_map) << wayShift

  // logical offset -> physical (way, set)
  def slotOf(off: UInt): (UInt, UInt) = {
    val rank = off >> wayShift
    val hits = VecInit((0 until nWays).map(w => way_map(w) && PopCount(way_map & ((1 << w) - 1).U) === rank))
    (PriorityEncoder(hits.asUInt), off(wayShift-1, log2Ceil(slotB)))
  }

  def inMem(a: UInt, len: UInt): Bool =
    a >= memBase.U && (a +& len) <= (memBase + memSize).U

  // spm_ld / spm_st LMUL = 1 view of vtype
  val vsew   = io.vconfig.vtype.vsew
  val vlmax1 = (vLen.U >> (vsew + 3.U))
  val vlEff  = Mux(io.vconfig.vl > vlmax1, vlmax1, io.vconfig.vl)

  // ---------------------------------------------------------------------------------------------
  // L2 command sequencing
  val l2cmd    = Reg(UInt(L2Cmd.width.W))
  val l2slot   = Reg(UInt(log2Ceil(nSlots + 1).W)) // current slot of a multi-slot span
  val ldBuf    = Reg(Vec(nSlots, UInt((slotB*8).W)))
  val stData   = Reg(UInt(vLen.W))
  val stMask   = Reg(UInt(vlenb.W))
  val sweepMap = Reg(UInt(nWays.W))
  val curRob   = Reg(UInt(robAddrSz.W))

  // counters pending ROB commit (one instruction at a time)
  val pend_valid = RegInit(false.B)
  val pend_rob   = Reg(UInt(robAddrSz.W))
  val pend_cnt   = Reg(UInt(log2Ceil(CF.COUNTERS.size).W))
  val pend_commit = (0 until coreWidth).map(w => io.commit_valid(w) && io.commit_rob_idx(w) === pend_rob).reduce(_||_)
  when (pend_valid && pend_commit) {
    pend_valid := false.B
    for (i <- Seq(CNT_LD, CNT_ST, CNT_CP, CNT_WB)) { when (pend_cnt === i.U) { cnt(i) := cnt(i) + 1.U } }
  }
  when (io.exception) { pend_valid := false.B }
  def retireCount(i: UInt): Unit = {
    pend_valid := true.B
    pend_rob   := uop.rob_idx
    pend_cnt   := i
  }

  io.busy := state =/= s_idle

  io.req.ready := state === s_idle
  when (io.req.fire) {
    uop   := io.req.bits.uop
    rs1   := io.req.bits.rs1_data
    rs2   := io.req.bits.rs2_data
    rd    := 0.U
    xc_valid := false.B
    state := s_exec
  }

  def fault(code: Int, flagBit: Int, t: UInt): Unit = {
    xc_valid := true.B
    xc_cause := CF.CAUSE_SPM_FAULT.U
    tval     := t
    ctl_flags := ctl_flags | (BigInt(1) << (flagBit - CF.SPM_CTL_FAULT_FLAGS.lsb)).U
    state    := s_resp
  }
  def illegal(): Unit = {
    xc_valid := true.B
    xc_cause := Causes.illegal_instruction.U
    state    := s_resp
  }
  def accessFault(cause: UInt, t: UInt): Unit = {
    xc_valid := true.B
    xc_cause := cause
    tval     := t
    state    := s_resp
  }

  val curSlotOff = Mux(isLd || isSt, (spmOff >> log2Ceil(slotB)) << log2Ceil(slotB), spmOff) + (l2slot << log2Ceil(slotB))
  val (slotWay, slotSet) = slotOf(curSlotOff)

  when (state === s_exec) {
    curRob := uop.rob_idx
    l2slot := 0.U
    when (isCfg) {
      when (rs1 > CF.SPM_CONFIG_MAX_SELECTOR.U) { illegal() } .otherwise {
        writeSel(rs1, rs2)
        state := s_resp
      }
    } .elsewhen (isAlc) {
      val bm = fld(CF.SPM_ALLOC_RS1_WAY_BITMAP, rs1)
      val ok = fld(CF.SPM_ALLOC_RS1_RESERVED, rs1) === 0.U && bm =/= 0.U && (bm & way_map) === 0.U &&
               PopCount(bm | way_map) <= CF.L2_MAX_SPM_WAYS.U
      when (!ok) { fault(CF.SPM_FAULT_ILLEGAL_BITMAP, CF.SPM_FAULT_ILLEGAL_BITMAP_FLAG_BIT, rs1) } .otherwise {
        way_map := way_map | bm
        rd      := way_map | bm
        state   := s_resp
      }
    } .elsewhen (isDal) {
      val bm   = fld(CF.SPM_DEALLOC_RS1_WAY_BITMAP, rs1)
      val pres = fld(CF.SPM_DEALLOC_RS1_PRESERVE, rs1).asBool
      val ok   = fld(CF.SPM_DEALLOC_RS1_RESERVED, rs1) === 0.U && bm =/= 0.U && (bm & ~way_map) === 0.U
      // spm_backing_ptr is stored as written; zero / misaligned is BACKING_INVALID here, a spill target
      // outside main memory (PMA) is found by the L2's read-only pre-pass of the preserve sweep
      val backOk  = spm_backing =/= 0.U &&
                    spm_backing(log2Ceil(CF.SPM_BACKING_PTR_ALIGN_BYTES)-1, 0) === 0.U
      when (!ok) { fault(CF.SPM_FAULT_ILLEGAL_BITMAP, CF.SPM_FAULT_ILLEGAL_BITMAP_FLAG_BIT, rs1) }
      .elsewhen (pres && !backOk) { fault(CF.SPM_FAULT_BACKING_INVALID, CF.SPM_FAULT_BACKING_INVALID_FLAG_BIT, spm_backing) }
      .otherwise {
        sweepMap := bm
        l2cmd    := L2Cmd.SWEEP
        state    := s_l2req
      }
    } .otherwise { // spm_ld / spm_st / spm_cp / spm_wb
      val vIllegal = (isLd || isSt) && (io.vconfig.vtype.vill || io.vstart =/= 0.U || (isLd && !vm && vd === 0.U))
      val misal = Mux(isLd || isSt, (spmOff & (vlenb-1).U) =/= 0.U,
                      spmOff(log2Ceil(slotB)-1, 0) =/= 0.U || regAddr(log2Ceil(CF.BRIDGE_ALIGN_BYTES)-1, 0) =/= 0.U)
      val oob = spmOff < spm_base || spanEnd > spm_bound || spanEnd > spmSize
      when (vIllegal) { illegal() }
      .elsewhen (!ctl_enable) { fault(CF.SPM_FAULT_NOT_ENABLED, CF.SPM_FAULT_NOT_ENABLED_FLAG_BIT, spmOff) }
      .elsewhen (misal) { fault(CF.SPM_FAULT_MISALIGNED, CF.SPM_FAULT_MISALIGNED_FLAG_BIT, spmOff) }
      .elsewhen (oob) { fault(CF.SPM_FAULT_OUT_OF_BOUNDS, CF.SPM_FAULT_OUT_OF_BOUNDS_FLAG_BIT, spmOff) }
      .elsewhen ((isCp || isWb) && !inMem(regAddr, CF.BRIDGE_BYTES.U)) {
        // the regular-memory side of a bridge must be main memory
        accessFault(Mux(isCp, Causes.load_access.U, Causes.store_access.U), regAddr)
      }
      .otherwise {
        l2cmd := MuxCase(L2Cmd.READ, Seq(isSt -> L2Cmd.WRITE, isCp -> L2Cmd.CP, isWb -> L2Cmd.WB))
        state := Mux(isSt, s_vissue, s_l2req)
      }
    }
  }

  // ---------------------------------------------------------------------------------------------
  // L2 port
  val sub = if (nSlots == 1 && vlenb < slotB) spmOff(log2Ceil(slotB)-1, log2Ceil(vlenb)) else 0.U
  val slotWdata = Wire(UInt((slotB*8).W))
  val slotWmask = Wire(UInt(slotB.W))
  if (vlenb < slotB) {
    slotWdata := stData << (sub * vLen.U)
    slotWmask := stMask << (sub * vlenb.U)
  } else {
    slotWdata := (stData >> (l2slot * (slotB*8).U))(slotB*8-1, 0)
    slotWmask := (stMask >> (l2slot * slotB.U))(slotB-1, 0)
  }

  io.l2.wayMap := way_map
  io.l2.req.valid := state === s_l2req
  io.l2.req.bits.cmd      := l2cmd
  io.l2.req.bits.way      := slotWay
  io.l2.req.bits.set      := slotSet
  io.l2.req.bits.owner    := ctl_owner
  io.l2.req.bits.addr     := Mux(l2cmd === L2Cmd.SWEEP, spm_backing, regAddr)
  io.l2.req.bits.wdata    := slotWdata
  io.l2.req.bits.wmask    := slotWmask
  io.l2.req.bits.ways     := sweepMap
  io.l2.req.bits.preserve := fld(CF.SPM_DEALLOC_RS1_PRESERVE, rs1).asBool
  io.l2.req.bits.oldMap   := way_map
  when (io.l2.req.fire) { state := s_l2wait }

  when (state === s_l2wait && io.l2.resp.valid) {
    val r = io.l2.resp.bits
    when (r.conv === Conv.CLEAN) { cnt(CNT_CC) := cnt(CNT_CC) + 1.U }
    when (r.conv === Conv.DIRTY) { cnt(CNT_CD) := cnt(CNT_CD) + 1.U }
    when (l2cmd === L2Cmd.SWEEP && r.backingInvalid) {
      fault(CF.SPM_FAULT_BACKING_INVALID, CF.SPM_FAULT_BACKING_INVALID_FLAG_BIT, spm_backing)
    } .elsewhen (l2cmd === L2Cmd.SWEEP) {
      cnt(CNT_SP) := cnt(CNT_SP) + r.spills
      rd          := r.spills
      way_map     := way_map & ~sweepMap
      state       := s_resp
    } .elsewhen (isLd || isSt) {
      ldBuf(l2slot) := r.rdata
      l2slot := l2slot + 1.U
      when (l2slot === (nSlots-1).U) {
        state := Mux(isLd, s_vissue, s_vwait)
      } .otherwise {
        state := s_l2req
      }
    } .otherwise { // spm_cp / spm_wb
      retireCount(Mux(isCp, CNT_CP.U, CNT_WB.U))
      state := s_resp
    }
  }

  // ---------------------------------------------------------------------------------------------
  // spm_ld / spm_st on the VPU as vle<SEW>.v / vse<SEW>.v (unit stride, LMUL = 1, base address 0 of the span)
  val widthEnc = MuxLookup(vsew, 0.U(3.W), Seq(0.U -> 0.U(3.W), 1.U -> 5.U(3.W), 2.U -> 6.U(3.W), 3.U -> 7.U(3.W)))
  val vInst = Cat(0.U(6.W), vm, 0.U(5.W), inst(19, 15), widthEnc, vd, Mux(isLd, 0x07.U(7.W), 0x27.U(7.W)))
  io.vreq.valid := state === s_vissue
  io.vreq.bits := DontCare
  io.vreq.bits.uop := uop
  io.vreq.bits.uop.inst := vInst
  io.vreq.bits.rs1_data := 0.U
  io.vreq.bits.rs2_data := 0.U
  io.vreq.bits.rs3_data := 0.U
  io.vreq.bits.pred_data := false.B
  io.vreq.bits.kill := false.B
  io.vec.active := state === s_vissue
  io.vec.vl     := vlEff
  io.vec.ld_data := {
    val all = Cat(ldBuf.reverse)
    if (vlenb < slotB) (all >> (sub * vLen.U))(vLen-1, 0) else all
  }
  when (io.vreq.fire) { state := Mux(isSt, s_vstore, s_vwait) }

  when (state === s_vstore && io.vec.st.valid) {
    stData := io.vec.st.bits.data
    stMask := io.vec.st.bits.mask
    state  := s_l2req
  }
  io.vec.st_done := RegNext(state === s_l2wait && io.l2.resp.valid && isSt && l2slot === (nSlots-1).U, false.B)

  when (state === s_vwait && io.vdone.valid && io.vdone.bits === curRob) {
    when (!io.vxcpt) { retireCount(Mux(isLd, CNT_LD.U, CNT_ST.U)) }
    state := s_idle
  }

  // ---------------------------------------------------------------------------------------------
  // Scalar completion (everything except a successful spm_ld / spm_st, which the VPU completes)
  io.resp.valid := state === s_resp
  io.resp.bits := DontCare
  io.resp.bits.uop := uop
  io.resp.bits.data := rd
  io.resp.bits.predicated := false.B
  io.resp.bits.fflags.valid := false.B
  io.resp.bits.mxcpt.valid := false.B
  io.resp.bits.sfence.valid := false.B
  io.xcpt.valid := io.resp.fire && xc_valid
  io.xcpt.bits.uop := uop
  io.xcpt.bits.cause := xc_cause
  // access faults report reg_addr; spm_fault takes the full-XLEN io.tval in the core; illegal-instruction: 0
  io.xcpt.bits.badvaddr := Mux(xc_cause === Causes.illegal_instruction.U, 0.U, tval(coreMaxAddrBits-1, 0))
  when (io.resp.fire) { state := s_idle }
}
