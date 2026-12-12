// See LICENSE.TT for license details.
package boom.exu

import chisel3._
import chisel3.util._

import org.chipsalliance.cde.config.Parameters
import freechips.rocketchip.rocket.{VConfig, VType}
import freechips.rocketchip.tile.{CacheFlexKey, CacheFlexL2Port}
import freechips.rocketchip.subsystem.ExtMem

import boom.common._
import boom.util._

/** Request queue that supports speculation.
 * 
 * This allows requests to be killed much closer to the OVI boundary.
 */ 
/**
 * OP-V arithmetic encodings that the VPU classifies (the class tables of vsrc/vpu/tt_vec_illegal.sv) and that may
 * therefore be issued before the PNR, i.e. speculatively, and be killed later. The VPU does not flag every reserved
 * encoding as illegal, and a killed unclassified instruction (e.g. a wrong-path fetch from the middle of a 32-bit
 * instruction) wedges it; such encodings -- and the few legal vs1-selected unary / move forms left out here -- are
 * issued only once they reach the PNR.
 */
object VpuSpeculativeOk {
  def apply(inst: UInt): Bool = {
    val f3 = inst(14, 12)
    val f6 = inst(31, 26)
    def in(xs: Seq[Int]): Bool = xs.map(x => f6 === x.U).reduce(_ || _)
    val opi = in(Seq(0x00, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x09, 0x0a, 0x0b, 0x0c, 0x0e, 0x10, 0x11, 0x12, 0x13,
                     0x17, 0x20, 0x21, 0x22, 0x23, 0x25, 0x27, 0x28, 0x29, 0x2a, 0x2b) ++ (0x18 to 0x1f) ++ (0x2c to 0x2f)) ||
              (f6 === 0x0f.U && f3 =/= 0.U) || (in(Seq(0x30, 0x31)) && f3 === 0.U)
    val opm = (in(0x00 to 0x07) && f3 === 2.U) || in(0x08 to 0x0b) || (in(Seq(0x0e, 0x0f)) && f3 === 6.U) ||
              in((0x20 to 0x27) ++ Seq(0x29, 0x2b, 0x2d, 0x2f) ++ (0x30 to 0x37) ++ Seq(0x38) ++ (0x3a to 0x3f))
    val opf = in(Seq(0x00, 0x02, 0x04, 0x06, 0x08, 0x09, 0x0a, 0x20, 0x21, 0x24, 0x27) ++ (0x28 to 0x2f) ++
                 Seq(0x18, 0x19, 0x1b, 0x1c, 0x1d, 0x1f, 0x30, 0x32, 0x38, 0x3c, 0x3d, 0x3e, 0x3f, 0x34, 0x36)) ||
              (in(Seq(0x0e, 0x0f, 0x17)) && f3 === 5.U) || (in(Seq(0x01, 0x03, 0x05, 0x07, 0x31, 0x33)) && f3 === 1.U)
    inst(6, 0) === "b1010111".U && MuxLookup(f3, false.B, Seq(
      0.U -> opi, 3.U -> opi, 4.U -> opi, 2.U -> opm, 6.U -> opm, 1.U -> opf, 5.U -> opf))
  }
}

class OviReqQueue(val num_entries: Int)(implicit p: Parameters)
  extends BoomModule
{
  val io = IO(new Bundle {
    val enq = DeqIO(new FuncUnitReq(xLen))
    val deq = EnqIO(new FuncUnitReq(xLen))
    val count = Output(UInt(log2Ceil(num_entries + 1).W))

    val rob_pnr_idx, rob_head_idx = Input(UInt(robAddrSz.W))
    val brupdate = Input(new BrUpdateInfo())
    val exception = Input(Bool())
  })

  val entries = Reg(Vec(num_entries, new FuncUnitReq(xLen)))
  val entries_valid = RegInit(VecInit.fill(num_entries)(false.B))
  val enq_ptr, deq_ptr = RegInit(0.U(log2Ceil(num_entries).W))

  ////////////////////////////////////////////////////////////////

  // these are the type of instructions that send a memop sync start
  // in the VPU. so i will send just these non-speculatively..
  val deq_is_load_store = (
    (io.deq.bits.uop.inst(6,0) === 7.U) ||
    (io.deq.bits.uop.inst(6,0) === 39.U)
  )
  // for some reason same-cycle kills dont work on VPU
  val kill_on_deq = (is_killed(io.deq.bits.uop))

  io.count := PopCount(entries_valid)

  // Allow enqueue when not full
  io.enq.ready := entries_valid.asUInt =/= Fill(num_entries, 1.U)

  // Allow dequeue when not empty and past PNR
  io.deq.valid := entries_valid.asUInt =/= 0.U && (
    IsOlder(io.deq.bits.uop.rob_idx, io.rob_pnr_idx, io.rob_head_idx)
    || (io.deq.bits.uop.rob_idx === io.rob_pnr_idx)
    || (!kill_on_deq && (
      !deq_is_load_store && VpuSpeculativeOk(io.deq.bits.uop.inst))) // <= allow known non-load/store to bypass PNR
  )

  ////////////////////////////////////////////////////////////////

  // Keep branch masks up-to-date
  for (idx <- 0 until num_entries) {
    val new_mask = GetNewBrMask(io.brupdate, entries(idx).uop)
    entries(idx).uop.br_mask := new_mask
  }

  def is_killed(uop: MicroOp): Bool = (
    // For exceptions, kill everything past the PNR
    (io.exception && !IsOlder(uop.rob_idx, io.rob_pnr_idx, io.rob_head_idx))
    // For branch mispredictions, kill based on branch masks
    || IsKilledByBranch(io.brupdate, uop)
  )
  val killed_entries = VecInit.tabulate(num_entries)(idx =>
    entries_valid(idx) && is_killed(entries(idx).uop)
  )

  for (idx <- 0 until num_entries)
    when(killed_entries(idx)) { entries_valid(idx) := false.B }

  // Take killed entries into account when finding a place for the next entry
  val new_enq_ptr = Mux(
    killed_entries.asUInt === 0.U,
    enq_ptr,
    AgePriorityEncoder(killed_entries, deq_ptr)
  )

  // Instructions might already be killed by the time they arrive
  val do_enq = io.enq.fire && !(
    IsKilledByBranch(io.brupdate, io.enq.bits.uop) ||
    io.exception || RegNext(io.exception)
  )
  when(do_enq) {
    entries(new_enq_ptr) := io.enq.bits
    entries(new_enq_ptr).uop.br_mask := GetNewBrMask(io.brupdate, io.enq.bits.uop)
    entries_valid(new_enq_ptr) := true.B
  }
  enq_ptr := Mux(do_enq, WrapInc(new_enq_ptr, num_entries), new_enq_ptr)

  when(io.deq.fire) {
    entries_valid(deq_ptr) := false.B
    deq_ptr := WrapInc(deq_ptr, num_entries)
  }
  io.deq.bits := entries(deq_ptr)
}

class VecConfigUnit(implicit p: Parameters) extends BoomModule
{
  val io = IO(new Bundle {
    val req  = Flipped(new DecoupledIO(new FuncUnitReq(xLen)))
    val resp = new DecoupledIO(new FuncUnitResp(xLen))

    val set_vtype = Output(Valid(new VType))
    val set_vl    = Output(Valid(UInt(log2Up(maxVLMax + 1).W)))
  })

  val avl_imm = ImmGen(io.req.bits.uop.imm_packed, io.req.bits.uop.ctrl.imm_sel).asUInt
  // vsetvli: zimm[10:0] = imm_packed(18,8); vsetivli (inst[31:30]=11): zimm[9:0] = imm_packed(17,8). Keep the reserved
  // bits so VType.fromUInt sets vill for any non-zero one.
  val vtype_imm = ((!io.req.bits.uop.imm_packed(19) && io.req.bits.uop.imm_packed(18)) ## io.req.bits.uop.imm_packed(17,8)).pad(xLen)

  val vtype_raw = Wire(UInt())
  val avl = Wire(UInt(xLen.W))
  when (io.req.bits.uop.ctrl.imm_sel === IS_IVLI) {
      vtype_raw := vtype_imm
      avl       := avl_imm
  } .elsewhen (io.req.bits.uop.ctrl.imm_sel === IS_VLI) {
      vtype_raw := vtype_imm
      avl       := io.req.bits.rs1_data
  } .otherwise {
      vtype_raw := io.req.bits.rs2_data
      avl       := io.req.bits.rs1_data
  }

  val vl    = Wire(UInt())
  val vtype = VType.fromUInt(vtype_raw, false)
  // vsetvl(i) with rd=x0 and rs1=x0 doesn't update vl CSR
  val set_vl =
    io.req.bits.uop.ctrl.imm_sel === IS_IVLI ||
    io.req.bits.uop.ldst =/= 0.U ||
    io.req.bits.uop.lrs1 =/= 0.U
  // vsetvl(i) with rd!=x0 and rs1=x0 sets vl to VLMAX
  val set_vlmax =
    io.req.bits.uop.ctrl.imm_sel =/= IS_IVLI &&
    io.req.bits.uop.ldst =/= 0.U &&
    io.req.bits.uop.lrs1 === 0.U
  when (set_vlmax) {
    vl := VType.computeVL(avl, vtype_raw, 0.U, 0.B, 1.B, 0.B)
  } .otherwise {
    vl := VType.computeVL(avl, vtype_raw, 0.U, 0.B, 0.B, 0.B)
  }

  io.req.ready  := true.B
  io.resp.valid := io.req.fire

  io.resp.bits.uop          := io.req.bits.uop
  io.resp.bits.data         := vl
  io.resp.bits.fflags.valid := false.B

  io.set_vtype.valid        := io.resp.valid
  io.set_vtype.bits         := vtype

  io.set_vl.valid           := set_vl && io.resp.valid
  io.set_vl.bits            := vl
}

class OviWrapperCoreIO(implicit p: Parameters) extends BoomBundle
{
  val rob_pnr_idx, rob_head_idx = Input(UInt(robAddrSz.W))
  val exception = Input(Bool())

  val set_vtype = Output(Valid(new VType))
  val set_vl    = Output(Valid(UInt(log2Up(maxVLMax + 1).W)))
  val reset_vstart = Output(Bool())

  val vconfig = Input(new VConfig())
  val vxrm    = Input(UInt(2.W))
  val vstart  = Input(UInt(log2Ceil(vLen+1).W))
  val vGenIO  = Flipped(new boom.lsu.VGenIO)
  val debug_wb_vec_valid = Output(Bool())
  val debug_wb_vec_wdata = Output(UInt((vLen * 8).W))
  val debug_wb_vec_wmask = Output(UInt(8.W))

  // fault-only-first load that hit a fault at element k>0: shrink vl to k, applied by the core at ROB commit
  val set_vl_ff    = Output(Valid(new Bundle {
    val rob_idx = UInt(robAddrSz.W)
    val vl      = UInt(log2Up(maxVLMax + 1).W)
  }))
  val xcpt         = Output(Valid(new Exception)) // vector exception of a completing uop, for the ROB
  val xcpt_vstart  = Output(UInt(log2Ceil(vLen+1).W))
  val xcpt_has_vstart = Output(Bool())
  val commit_valid = Input(Vec(coreWidth, Bool()))   // ROB commit of this cycle (vec uops only matter)
  val commit_rob_idx = Input(Vec(coreWidth, UInt(robAddrSz.W)))

  val set_vxsat = Output(Valid(UInt(robAddrSz.W))) // vxsat of a completed vec uop (bits = rob_idx); applied at ROB commit

  // CacheFlex (when enabled): external CSRs, SPM port to the L2, full-XLEN spm_fault tval, busy (watchdog)
  val cf_csr  = p(CacheFlexKey).map(_ => new CacheFlexCsrIO)
  val cf_l2   = p(CacheFlexKey).map(c => new CacheFlexL2Port(c))
  val cf_tval = Output(UInt(xLen.W))
  val cf_busy = Output(Bool())
}

class OviWrapperWrapper(implicit p: Parameters) extends BoomModule // Yeah...
{
  val io = IO(new Bundle {
    val fcsr_rm = Input(UInt(3.W))
    val req = Flipped(new DecoupledIO(new FuncUnitReq(xLen)))
    val resp = new DecoupledIO(new FuncUnitResp(xLen))
    val core = new OviWrapperCoreIO
    val brupdate = Input(new BrUpdateInfo())
  })

  ////////////////////////////////////////////////////////////////

  val req_queue = Module(new OviReqQueue(8))
  
  req_queue.io.enq <> io.req
  // The request pipeline takes several cycles to stall
  io.req.ready := req_queue.io.count <= (req_queue.num_entries - 3).U
  assert(!(req_queue.io.enq.valid && !req_queue.io.enq.ready),
         "OviReqQueue overflow")

  req_queue.io.rob_pnr_idx  := io.core.rob_pnr_idx
  req_queue.io.rob_head_idx := io.core.rob_head_idx
  req_queue.io.brupdate     := io.brupdate
  req_queue.io.exception    := io.core.exception

  val req_queue_uopc_is_vec    = ((req_queue.io.deq.bits.uop.uopc === uopVEC)      )
  val req_queue_uopc_is_cf     = req_queue.io.deq.bits.uop.uopc === uopCF
  val req_queue_uopc_is_config = ((req_queue.io.deq.bits.uop.uopc === uopVSETVL)  ||
                                  (req_queue.io.deq.bits.uop.uopc === uopVSETVLI) ||
                                  (req_queue.io.deq.bits.uop.uopc === uopVSETIVLI) )

  ////////////////////////////////////////////////////////////////

  val vec_config_unit = Module(new VecConfigUnit())

  io.core.set_vtype    := vec_config_unit.io.set_vtype
  io.core.set_vl       := vec_config_unit.io.set_vl
  io.core.reset_vstart := false.B // default value

  ////////////////////////////////////////////////////////////////

  val ovi_wrapper = Module(new OviWrapper())

  ovi_wrapper.io.vconfig <> io.core.vconfig
  ovi_wrapper.io.vxrm    <> io.core.vxrm
  ovi_wrapper.io.fcsr_rm <> io.fcsr_rm
  ovi_wrapper.io.vstart  <> io.core.vstart

  ovi_wrapper.io.vGenIO <> io.core.vGenIO

  ovi_wrapper.io.core.rob_pnr_idx  := io.core.rob_pnr_idx
  ovi_wrapper.io.core.rob_head_idx := io.core.rob_head_idx
  ovi_wrapper.io.core.brupdate     := io.brupdate
  ovi_wrapper.io.core.exception    := io.core.exception

  ovi_wrapper.io.debug_wb_vec_valid <> io.core.debug_wb_vec_valid
  ovi_wrapper.io.debug_wb_vec_wdata <> io.core.debug_wb_vec_wdata
  ovi_wrapper.io.debug_wb_vec_wmask <> io.core.debug_wb_vec_wmask

  ////////////////////////////////////////////////////////////////

  req_queue.io.deq.nodeq()
  vec_config_unit.io.req.noenq()
  ovi_wrapper.io.req.noenq()

  // vstart != 0 is only ever seen by one vector instruction (the first after csrw vstart / a trap). CSR vstart is
  // cleared at ROB commit (not at issue), so such an instruction is issued only when it is the ROB head (it can no
  // longer be squashed) and younger vector instructions wait until the clear has happened.
  val vstart_busy = RegInit(false.B)
  val vstart_nz   = io.core.vstart =/= 0.U
  val vstart_block = req_queue_uopc_is_vec && (
    vstart_busy || (vstart_nz && req_queue.io.deq.bits.uop.rob_idx =/= io.core.rob_head_idx))
  when (io.core.exception) {
    vstart_busy := false.B
  } .elsewhen (req_queue_uopc_is_vec && req_queue.io.deq.fire && vstart_nz) {
    vstart_busy := true.B
  } .elsewhen (!vstart_nz) {
    vstart_busy := false.B
  }

  // Fault-only-first loads can shrink vl (applied at their commit): younger instructions must not issue with a stale
  // vl, so everything behind an ff load waits until it commits (or is flushed).
  val deq_inst   = req_queue.io.deq.bits.uop.inst
  val deq_is_ff  = req_queue_uopc_is_vec && deq_inst(6,0) === 7.U && deq_inst(27,26) === 0.U && deq_inst(24,20) === 16.U
  val ff_busy    = RegInit(false.B)
  val ff_rob_idx = Reg(UInt(robAddrSz.W))
  val ff_committed = (0 until coreWidth).map(w => io.core.commit_valid(w) && io.core.commit_rob_idx(w) === ff_rob_idx).reduce(_||_)
  when (io.core.exception || ff_committed) {
    ff_busy := false.B
  } .elsewhen (deq_is_ff && req_queue.io.deq.fire) {
    ff_busy    := true.B
    ff_rob_idx := req_queue.io.deq.bits.uop.rob_idx
  }

  // vset* writes vl/vtype in the CSRFile as soon as it fires, so hold it until it is the non-speculative ROB head
  val config_block = req_queue_uopc_is_config && req_queue.io.deq.bits.uop.rob_idx =/= io.core.rob_head_idx

  ////////////////////////////////////////////////////////////////
  // CacheFlex unit: serialized CacheFlex instructions (unique uops, issued only as the ROB head)

  val cf_unit = p(CacheFlexKey).map { _ =>
    val mem = p(ExtMem).getOrElse(throw new java.lang.IllegalArgumentException("CacheFlex requires a main memory port (ExtMem)")).master
    Module(new CacheFlexUnit(mem.base, mem.size))
  }
  ovi_wrapper.io.spm := DontCare
  ovi_wrapper.io.spm.active  := false.B
  ovi_wrapper.io.spm.st_done := false.B
  io.core.cf_tval := 0.U
  io.core.cf_busy := false.B
  cf_unit.foreach { cf =>
    cf.io.req.noenq()
    cf.io.vreq.nodeq()
    cf.io.resp.ready := false.B
    cf.io.vconfig := io.core.vconfig
    cf.io.vstart  := io.core.vstart
    cf.io.commit_valid   := io.core.commit_valid
    cf.io.commit_rob_idx := io.core.commit_rob_idx
    cf.io.exception      := io.core.exception
    cf.io.csr <> io.core.cf_csr.get
    io.core.cf_l2.get <> cf.io.l2
    io.core.cf_tval := cf.io.tval
    io.core.cf_busy := cf.io.busy
    ovi_wrapper.io.spm <> cf.io.vec
    cf.io.vdone.valid := ovi_wrapper.io.resp.valid
    cf.io.vdone.bits  := ovi_wrapper.io.resp.bits.uop.rob_idx
    cf.io.vxcpt       := ovi_wrapper.io.xcpt.valid
  }
  val cf_blocks = cf_unit.map(_.io.busy).getOrElse(false.B)

  when(req_queue_uopc_is_vec && !vstart_block && !ff_busy && !cf_blocks) {
    ovi_wrapper.io.req   <> req_queue.io.deq
  }.elsewhen(req_queue_uopc_is_config && !config_block && !ovi_wrapper.io.resp.valid && !ff_busy && !cf_blocks) {
    vec_config_unit.io.req <> req_queue.io.deq
  }.elsewhen(req_queue_uopc_is_cf && req_queue.io.deq.bits.uop.rob_idx === io.core.rob_head_idx) {
    cf_unit.foreach { cf => cf.io.req <> req_queue.io.deq }
  }
  // spm_ld / spm_st go to the VPU from the CacheFlex unit
  cf_unit.foreach { cf =>
    when (cf.io.vreq.valid) { ovi_wrapper.io.req <> cf.io.vreq }
  }

  val cf_resp_valid = cf_unit.map(_.io.resp.valid).getOrElse(false.B)
  when(ovi_wrapper.io.resp.valid) {
    io.resp <> ovi_wrapper.io.resp
    vec_config_unit.io.resp.nodeq()
  }.elsewhen(cf_resp_valid) {
    // the writeback port has no back-pressure (resp.ready is DontCare upstream): a CF response is taken in the
    // cycle it is driven
    cf_unit.foreach { cf => io.resp <> cf.io.resp; cf.io.resp.ready := true.B }
    vec_config_unit.io.resp.nodeq()
    ovi_wrapper.io.resp.nodeq()
  }.otherwise {
    io.resp <> vec_config_unit.io.resp
    ovi_wrapper.io.resp.nodeq()
  }

  // vstart is reset by the core when a non-trapping vector instruction commits (reset_vstart is unused now)

  ////////////////////////////////////////////////////////////////

  io.core.set_vxsat := ovi_wrapper.io.set_vxsat
  io.core.set_vl_ff       := ovi_wrapper.io.set_vl_ff
  io.core.xcpt            := ovi_wrapper.io.xcpt
  io.core.xcpt_vstart     := ovi_wrapper.io.xcpt_vstart
  io.core.xcpt_has_vstart := ovi_wrapper.io.xcpt_has_vstart
  cf_unit.foreach { cf =>
    when (cf.io.xcpt.valid) {
      io.core.xcpt            := cf.io.xcpt
      io.core.xcpt_vstart     := 0.U
      io.core.xcpt_has_vstart := false.B
    }
  }
}
