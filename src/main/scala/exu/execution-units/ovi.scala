// See LICENSE.TT for license details.
package boom.exu

import chisel3._
import chisel3.util._

import org.chipsalliance.cde.config.Parameters
import freechips.rocketchip.rocket.{VConfig, VType}

import boom.common._
import boom.util._

/** Request queue that supports speculation.
 * 
 * This allows requests to be killed much closer to the OVI boundary.
 */ 
class OviReqQueue(val num_entries: Int, val nonSpeculative: Boolean = false)(implicit p: Parameters) // CacheFlex (TASK-8): nonSpeculative = every request waits for the PNR (CF only, B12 workaround)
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
      !deq_is_load_store)) // <= allow non-load/store to bypass PNR
  ); if (nonSpeculative) { io.deq.valid := entries_valid.asUInt =/= 0.U && (IsOlder(io.deq.bits.uop.rob_idx, io.rob_pnr_idx, io.rob_head_idx) || (io.deq.bits.uop.rob_idx === io.rob_pnr_idx)) } // CacheFlex (TASK-8)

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

  val set_vxsat = Output(Valid(UInt(robAddrSz.W))); val spm = p(freechips.rocketchip.cacheflex.CacheFlexKey).map(c => new SpmUnitCoreIO(c)) // vxsat of a completed vec uop (bits = rob_idx); applied at ROB commit. CacheFlex (TASK-8): spm = SPM unit <-> core (L2 sideband, SPM CSRs, TLB), None outside CF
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

  val req_queue = Module(new OviReqQueue(8, nonSpeculative = p(freechips.rocketchip.cacheflex.CacheFlexKey).isDefined)) // CacheFlex (TASK-8): B12 workaround in CF only (exu/spm-unit.scala)
  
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

  when(req_queue_uopc_is_vec && !vstart_block && !ff_busy) {
    ovi_wrapper.io.req   <> req_queue.io.deq
  }.elsewhen(req_queue_uopc_is_config && !config_block && !ovi_wrapper.io.resp.valid && !ff_busy) {
    vec_config_unit.io.req <> req_queue.io.deq
  }

  when(ovi_wrapper.io.resp.valid) {
    io.resp <> ovi_wrapper.io.resp
    vec_config_unit.io.resp.nodeq()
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

  ////////////////////////////////////////////////////////////////
  // CacheFlex (TASK-8): CacheFlex uops (custom-0 / custom-1) go to the SPM unit instead of the VPU /
  // vset unit. They are is_unique, so the request queue holds nothing else while one is in flight.
  // The SPM unit hands checked spm_ld / spm_st to the OviWrapper (VPU) itself. CF profiles only.
  p(freechips.rocketchip.cacheflex.CacheFlexKey).foreach { c =>
    val spm_unit = Module(new SpmUnit(c))
    spm_unit.io.core <> io.core.spm.get
    spm_unit.io.ovi  <> ovi_wrapper.io.spm.get
    spm_unit.io.vconfig   := io.core.vconfig
    spm_unit.io.vstart    := io.core.vstart
    spm_unit.io.exception := io.core.exception

    val deq_is_spm = SpmDecode.isSpmOpcode(req_queue.io.deq.bits.uop.inst)
    spm_unit.io.req.valid := req_queue.io.deq.valid && deq_is_spm
    spm_unit.io.req.bits  := req_queue.io.deq.bits
    when (deq_is_spm) {
      req_queue.io.deq.ready := spm_unit.io.req.ready
      ovi_wrapper.io.req.valid := false.B
      vec_config_unit.io.req.valid := false.B
    }
    spm_unit.io.vpuReq.ready := ovi_wrapper.io.req.ready
    when (spm_unit.io.vpuReq.valid) {
      ovi_wrapper.io.req.valid := true.B
      ovi_wrapper.io.req.bits  := spm_unit.io.vpuReq.bits
      req_queue.io.deq.ready   := false.B
    }
    assert(!(spm_unit.io.vpuReq.valid && req_queue.io.deq.valid && !deq_is_spm),
      "CacheFlex: vector request behind an in-flight CacheFlex op")

    when (spm_unit.io.resp.valid) {
      io.resp.valid := true.B
      io.resp.bits  := spm_unit.io.resp.bits
    }
    when (spm_unit.io.xcpt.valid) {
      io.core.xcpt            := spm_unit.io.xcpt
      io.core.xcpt_has_vstart := false.B
    }
    assert(!(spm_unit.io.resp.valid && (ovi_wrapper.io.resp.valid || vec_config_unit.io.resp.valid)),
      "CacheFlex: SPM unit completion collides with a VPU / vset completion")
    assert(!(spm_unit.io.xcpt.valid && ovi_wrapper.io.xcpt.valid), "CacheFlex: SPM unit / VPU exception collision")
  }
}
