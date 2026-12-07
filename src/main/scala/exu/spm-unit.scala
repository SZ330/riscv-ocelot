//******************************************************************************
// CacheFlex (TASK-8, Phase 2 Stage A): core-side SPM unit (ISA_ABI_SPEC.md sections 1-4,
// MICROARCH_HW_SPEC.md HW-009..HW-013, protocol results/phase2/rtl_cf/SIDEBAND.md).
//------------------------------------------------------------------------------
// Elaborated ONLY when p(CacheFlexKey) is defined (U50CacheFlex*); BL / SmallBobcat* builds contain
// none of this file's hardware.
//
// Stage A execution model (non-speculative, one op at a time):
//  * All seven CacheFlex instructions decode as is_unique (SpmDecode below): dispatch waits for an empty
//    ROB, an empty STQ and an ordered dcache (core.scala wait_for_empty_pipeline), and no younger
//    instruction dispatches until the CacheFlex op leaves the ROB (rob.scala s_wait_till_empty). When the
//    op reaches this unit it is the only instruction in the ROB: it cannot be squashed by a branch or an
//    older exception, and no interrupt can be taken in front of it (BOOM attaches interrupts at decode to
//    a younger instruction, which cannot dispatch). It either raises its own exception or commits.
//  * Every precise check (privilege at decode; legality; SPM side NOT_ENABLED, MISALIGNED, BOUNDS, then
//    OWNER via a read-only CHK; bridges: regular-side alignment, TLB translation with permissions/PMP,
//    PMA cacheability, spm_cp source bus error) completes before the first effect-bearing sideband
//    request (LD, ST, CP_COMMIT, WB, DEALLOC) or SPM CSR update, so a faulting instruction has zero
//    effect. The check order is the spike model's (sw/emulator/spike_cacheflex/cacheflex_ext.cc).
//  * spm_ld / spm_st: checks + CHK (+ LD with tag=1 into a vlenb buffer for spm_ld) here, then the op is
//    handed to the VPU, which OviWrapper presents with vle<SEW>.v / vse<SEW>.v. OviWrapper serves the
//    load-generator packets from the buffer / forwards the store-generator packets here; this unit sends
//    one ST with the active-byte mask before OviWrapper signals memop_sync_end.
//  * spm_cp / spm_wb / spm_config / spm_allocate / spm_deallocate execute completely here.
//  * CacheFlex (TASK-8) spm_deallocate PRESERVE: a read-only DL_CHK pass streams the logical offset of
//    every live slot owned by spm_ctl.OWNER_ID in the returned ways; each spill target
//    [backing + off, +64) is checked here (no 2^64 wrap, below 2^paddrBits, PMA-cacheable main memory
//    through the bridge TLB in passthrough mode, PMP write permission for the executing privilege mode)
//    before the DEALLOC (owner-scoped spill) is sent; any bad target -> spm_fault BACKING_INVALID with
//    zero effect (ISA_ABI §2 "Spill target validity").
// Stage A supports spans of one slot (vlenb <= 64 B, VLEN <= 512); wider VLENs are deferred.
// Every encoding, field, fault code, cause and geometry value comes from cacheflex.contracts.
//******************************************************************************

package boom.exu

import chisel3._
import chisel3.util._

import org.chipsalliance.cde.config.Parameters
import freechips.rocketchip.rocket.{VConfig, MStatus, TLBReq, TLBResp, Causes, CSR}
import freechips.rocketchip.util.uintToBitPat
import freechips.rocketchip.cacheflex._
import cacheflex.contracts.{CacheFlexConsts => C, CacheFlexDecode => D}

import FUConstants._
import boom.common._
import boom.util._

object SpmUnit {
  /** log2 of the largest TLB request (bridge granule) */
  def lgMaxSize(vLen: Int): Int = log2Ceil(math.max(C.SLOT_BYTES, vLen / 8))
}

/** CacheFlex (TASK-8): decode rows of the seven CacheFlex instructions. Added to the BOOM decode table
  * only when CacheFlexKey is defined (BL decodes them as illegal). Patterns: generated CacheFlexDecode.
  * All are is_unique; spm_ld/spm_st are is_vec (mstatus.VS == Off -> illegal at decode), the bridges and
  * management ops are scalar (legal with VS == Off). */
object SpmDecode extends DecodeConstants
{
  val table: Array[(BitPat, List[BitPat])] = Array(
                        //                                                                    frs3_en                            wakeup_delay
                        //     is val inst?                                                   |  imm sel                         |    bypassable
                        //     |  is fp inst?                                 rs1 regtype     |  |         uses_ldq              |    |  is_br
                        //     |  |  is dst single-prec?                      |       rs2 type|  |         |  uses_stq           |    |  |  is_sys_pc2epc
                        //     |  |  |  micro-opcode iq-type  func    dst     |       |       |  |         |  |  is_amo/fence/i  |    |  |  |  is unique
                        //     |  |  |  |            |        unit    regtype |       |       |  |         |  |  |  |  |  mem    |    |  |  |  |  flush on commit
                        //     |  |  |  |            |        |       |       |       |       |  |         |  |  |  |  |  cmd    |    |  |  |  |  |  csr cmd
                        //     |  |  |  |            |        |       |       |       |       |  |         |  |  |  |  |  |      |    |  |  |  |  |  |      is_vec
    D.SPM_LD            ->List(Y, N, X, uopVEC,      IQT_VEC, FU_VEC, RT_VEC, RT_FIX, RT_X,   N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, Y),
    D.SPM_ST            ->List(Y, N, X, uopVEC,      IQT_VEC, FU_VEC, RT_X,   RT_FIX, RT_X,   N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, Y),
    D.SPM_CP            ->List(Y, N, X, uopNOP,      IQT_VEC, FU_VEC, RT_X,   RT_FIX, RT_FIX, N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, N),
    D.SPM_CP_V          ->List(Y, N, X, uopNOP,      IQT_VEC, FU_VEC, RT_X,   RT_FIX, RT_FIX, N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, N),
    D.SPM_WB            ->List(Y, N, X, uopNOP,      IQT_VEC, FU_VEC, RT_X,   RT_FIX, RT_FIX, N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, N),
    D.SPM_WB_V          ->List(Y, N, X, uopNOP,      IQT_VEC, FU_VEC, RT_X,   RT_FIX, RT_FIX, N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, N),
    D.SPM_CONFIG        ->List(Y, N, X, uopNOP,      IQT_VEC, FU_VEC, RT_X,   RT_FIX, RT_FIX, N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, N),
    D.SPM_ALLOCATE      ->List(Y, N, X, uopNOP,      IQT_VEC, FU_VEC, RT_FIX, RT_FIX, RT_X,   N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, N),
    D.SPM_DEALLOCATE    ->List(Y, N, X, uopNOP,      IQT_VEC, FU_VEC, RT_FIX, RT_FIX, RT_X,   N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, N))

  /** management op (S/M only, registry privilege) */
  def isMgmt(inst: UInt): Bool = D.SPM_CONFIG === inst || D.SPM_ALLOCATE === inst || D.SPM_DEALLOCATE === inst
  def mgmtMinPriv: Int = {
    require(C.PRIV_SPM_CONFIG == C.PRIV_SPM_ALLOCATE && C.PRIV_SPM_CONFIG == C.PRIV_SPM_DEALLOCATE)
    C.PRIV_SPM_CONFIG
  }
  /** Rows appended to the BOOM decode table: the CacheFlex rows in CF profiles, nothing otherwise. */
  def tableFor(usingVector: Boolean, usingRoCC: Boolean)(implicit p: Parameters): Array[(BitPat, List[BitPat])] =
    if (p(CacheFlexKey).isDefined) {
      require(usingVector, "CacheFlex needs the vector unit")
      // CacheFlex (TASK-8, registry 1.6.0 ISA exclusivity): the CF decoder owns custom-0/custom-1, so a
      // CacheFlex config must not build a RoCC accelerator (BuildRoCC empty).
      require(C.ISA_EXCL_FORBID_ROCC_ON.toSet == Set(C.OPCODE_CUSTOM_0, C.OPCODE_CUSTOM_1))
      require(!usingRoCC, C.ISA_EXCL_RTL_REQUIREMENT)
      table
    } else Array()
  /** Decode-time illegal-instruction term: management ops below S-mode are illegal (CF profiles only;
    * returns `ill` itself otherwise, so no hardware is added). */
  def illegalOr(ill: Bool, inst: UInt, status: MStatus)(implicit p: Parameters): Bool =
    if (p(CacheFlexKey).isDefined) ill || (isMgmt(inst) && status.prv < mgmtMinPriv.U) else ill
  /** spm_ld / spm_st */
  def isVecOp(inst: UInt): Bool = D.SPM_LD === inst || D.SPM_ST === inst
  /** custom-0 / custom-1 opcode: only CacheFlex ops decode legally there in a CF core */
  def isSpmOpcode(inst: UInt): Bool = {
    require(C.FMT_SPM_V_OPCODE_LSB == 0 && C.FMT_SPM_MGMT_OPCODE_LSB == 0)
    inst(C.FMT_SPM_V_OPCODE_WIDTH - 1, 0) === C.OPCODE_CUSTOM_0.U ||
    inst(C.FMT_SPM_MGMT_OPCODE_WIDTH - 1, 0) === C.OPCODE_CUSTOM_1.U
  }
}

/** Core-facing IO of the SPM unit (carried through OviWrapperCoreIO.spm to exu/core.scala). */
class SpmUnitCoreIO(val c: CacheFlexParams)(implicit p: Parameters) extends BoomBundle
{
  val req       = Decoupled(new SpmReq(c))            // L2 sideband requests
  val resp      = Flipped(Decoupled(new SpmResp(c)))  // L2 sideband responses
  val csr       = Input(new SpmCsrState(c))
  val status    = Input(new MStatus)
  val vmEnabled = Input(Bool())                       // data accesses are translated (satp != Bare, dprv <= S)
  val setFault  = Output(Valid(UInt(C.SPM_CTL_FAULT_WIDTH.W)))
  val setWayMap = Output(Valid(UInt(c.nWays.W)))
  val cfgWrite  = Output(Valid(new SpmCfgWrite))
  val wbBusErr  = Output(Bool())                      // post-commit spm_wb destination bus error (pulse)
  val tlbReq    = Decoupled(new TLBReq(SpmUnit.lgMaxSize(vLen)))
  val tlbResp   = Input(new TLBResp)
  val xcptTval  = Output(Valid(UInt(xLen.W)))         // full 64-bit tval of an exception raised here
  val pmp       = Input(Vec(nPMPs, new freechips.rocketchip.rocket.PMP)) // CacheFlex (TASK-8): spill-target PMP
  val dlPending = Output(Bool())                      // CacheFlex (TASK-22): spm_deallocate DL_CHK / DEALLOC sweep pending
}

/** SPM unit <-> OviWrapper data path for spm_ld / spm_st (OviWrapper-side orientation). */
class OviSpmStPkt(val vLen: Int, val dmemBits: Int) extends Bundle
{
  val off  = UInt(log2Ceil(vLen / 8).W)          // byte offset inside the vlenb access
  val data = UInt(dmemBits.W)                    // right-aligned store data
  val size = UInt(log2Ceil(dmemBits / 8).W)      // log2(bytes)
  val fake = Bool()                              // masked-off run: no bytes
  val last = Bool()
}
class OviSpmIO(val vLen: Int, val dmemBits: Int) extends Bundle
{
  val ldData = Input(UInt(vLen.W))                       // spm_ld: the vlenb bytes read from the SPM
  val stPkt  = Output(Valid(new OviSpmStPkt(vLen, dmemBits)))
  val stDone = Input(Bool())                             // spm_st: ST installed -> memop_sync_end
}

class SpmUnit(val c: CacheFlexParams)(implicit p: Parameters) extends BoomModule
  with freechips.rocketchip.rocket.constants.MemoryOpConstants
{
  val vlenb = vLen / 8
  val slotBytes = C.SLOT_BYTES
  require(vlenb <= slotBytes, "CacheFlex Stage A SPM unit: spans of one 64 B slot only (VLEN <= 512)")
  require(c.slotBytes == slotBytes && c.nWays <= C.L2_WAY_BITMAP_WIDTH)
  require(C.SPM_DEALLOCATE_RS1_WAY_BITMAP_LSB == 0 && C.SPM_DEALLOCATE_RS1_WAY_BITMAP_WIDTH >= c.nWays)
  require(C.BRIDGE_GRAN_VLENB == 1 && C.BRIDGE_GRAN_SLOT64 == 0)
  require(C.bridgeAlign_SLOT64(vlenb) == C.bridgeBytes_SLOT64(vlenb) && C.bridgeAlign_VLENB(vlenb) == C.bridgeBytes_VLENB(vlenb))
  require(c.nSets * slotBytes == C.L2_WAY_BYTES)
  // CacheFlex (TASK-8): the precise-check order below (legality -> SPM side NOT_ENABLED, MISALIGNED,
  // BOUNDS, OWNER -> regular side misaligned, page fault, access fault) is the registry's
  // isa.exceptions.bridge_priority; fail elaboration if the generated order or causes ever differ.
  require(C.BRIDGE_PRIORITY.map(e => (e._1, e._3)) == Seq(1 -> "ILLEGAL_INSTRUCTION", 2 -> "NOT_ENABLED",
    3 -> "MISALIGNED", 4 -> "BOUNDS", 5 -> "OWNER", 6 -> "ADDR_MISALIGNED", 7 -> "PAGE_FAULT", 8 -> "ACCESS_FAULT"),
    "CacheFlex SPM unit: registry bridge_priority differs from the implemented check order")
  require(C.BRIDGE_PRIORITY.map(e => (e._4, e._5)) == Seq(
    (Causes.illegal_instruction, Causes.illegal_instruction)) ++ Seq.fill(4)((C.CAUSE_SPM_FAULT, C.CAUSE_SPM_FAULT)) ++ Seq(
    (Causes.misaligned_load, Causes.misaligned_store), (Causes.load_page_fault, Causes.store_page_fault),
    (C.CAUSE_BRIDGE_SRC_ACCESS_FAULT, C.CAUSE_BRIDGE_DST_ACCESS_FAULT)) &&
    C.CAUSE_BRIDGE_SRC_ACCESS_FAULT == Causes.load_access && C.CAUSE_BRIDGE_DST_ACCESS_FAULT == Causes.store_access,
    "CacheFlex SPM unit: registry bridge_priority causes differ from the implemented causes")
  val dmemBits = coreDataBits

  val io = IO(new Bundle {
    val req     = Flipped(Decoupled(new FuncUnitReq(xLen)))  // CacheFlex uop from the OVI request queue
    val vconfig = Input(new VConfig())
    val vstart  = Input(UInt(log2Ceil(vLen + 1).W))
    val resp    = Valid(new FuncUnitResp(xLen))              // completion without the VPU
    val xcpt    = Valid(new Exception)                       // precise exception (ROB vxcpt port)
    val vpuReq  = Decoupled(new FuncUnitReq(xLen))           // checked spm_ld / spm_st handed to the VPU
    val ovi     = Flipped(new OviSpmIO(vLen, dmemBits))
    val core    = new SpmUnitCoreIO(c)
    val exception = Input(Bool())
  })

  // ---------------------------------------------------------------- latched op
  val r     = Reg(new FuncUnitReq(xLen))
  val inst  = r.uop.inst
  val isLd  = D.SPM_LD === inst
  val isSt  = D.SPM_ST === inst
  val isCp  = D.SPM_CP === inst || D.SPM_CP_V === inst
  val isWb  = D.SPM_WB === inst || D.SPM_WB_V === inst
  val isCfg = D.SPM_CONFIG === inst
  val isAl  = D.SPM_ALLOCATE === inst
  val isDl  = D.SPM_DEALLOCATE === inst
  val isVec = isLd || isSt
  val isBr  = isCp || isWb
  val granV = inst(C.FMT_SPM_BRIDGE_GRAN_LSB) === C.BRIDGE_GRAN_VLENB.U

  // operands (registry operand asymmetry: spm_cp rs1=reg_va rs2=spm_off; spm_wb rs1=spm_off rs2=reg_va)
  val off   = Mux(isCp, r.rs2_data, r.rs1_data)
  val va    = Mux(isCp, r.rs1_data, r.rs2_data)
  // access bytes (= alignment): vlenb for spm_ld/st; bridge granule per isa.bridge_granularity
  val bytes   = Mux(isVec || granV, vlenb.U, C.bridgeBytes_SLOT64(vlenb).U)
  val lgBytes = Mux(isVec || granV, log2Ceil(vlenb).U, log2Ceil(C.bridgeBytes_SLOT64(vlenb)).U)

  val st = io.core.csr
  val vcfg = Reg(new VConfig())
  val vstartR = Reg(UInt(log2Ceil(vLen + 1).W))

  // ---------------------------------------------------------------- slot mapping (registry
  // l2.slot_mapping_reference): slot = off/64; way_rank = slot/sets; set = slot%sets;
  // physical way = way_rank-th set bit (LSB first) of WAY_MAP.  Meaningful only after the bounds check.
  val slot    = off >> log2Ceil(slotBytes)
  val set     = slot(c.setBits - 1, 0)
  val rank    = (slot >> c.setBits)(log2Ceil(c.nWays + 1) - 1, 0)
  val wayOH   = VecInit((0 until c.nWays).map { w =>
    st.wayMap(w) && PopCount(st.wayMap & ((1 << w) - 1).U(c.nWays.W)) === rank }).asUInt
  val way     = OHToUInt(wayOH)
  val subOff  = off(log2Ceil(slotBytes) - 1, 0)

  // ---------------------------------------------------------------- SPM-side checks (spike order:
  // NOT_ENABLED, MISALIGNED, BOUNDS; OWNER afterwards through CHK). Bounds also clamp to the active
  // capacity popcount(WAY_MAP) * way_bytes (registry spm_offset invariant).
  val end       = off +& bytes
  val cap       = PopCount(st.wayMap) << log2Ceil(C.L2_WAY_BYTES)
  val fNotEn    = !st.en
  val fMisal    = (off & (bytes - 1.U)) =/= 0.U
  val fBounds   = off < st.base || end > st.bound || end > cap
  val spmFault  = fNotEn || fMisal || fBounds
  val spmFcode  = Mux(fNotEn, C.SPM_FAULT_NOT_ENABLED.U, Mux(fMisal, C.SPM_FAULT_MISALIGNED.U, C.SPM_FAULT_BOUNDS.U))

  // ---------------------------------------------------------------- management-op legality
  val rs1 = r.rs1_data
  val wm  = st.wayMap
  // spm_allocate: l2.way_bitmap.rule over the full x[rs1] (CacheFlexConsts.wayBitmapLegal in hardware)
  val alTotal  = PopCount(wm | rs1(c.nWays - 1, 0))
  val alLegal  = rs1 =/= 0.U && (rs1 >> c.nWays) === 0.U &&
                 (if (C.L2_WAY_BITMAP_ALLOW_OVERLAP) true.B else (rs1(c.nWays - 1, 0) & wm) === 0.U) &&
                 alTotal >= C.L2_MIN_SPM_WAYS.U && alTotal <= C.maxSpmWays(c.nWays).U
  val alNewMap = wm | rs1(c.nWays - 1, 0)
  // spm_deallocate: bitmap a non-empty subset of WAY_MAP, rs1 bits above PRESERVE zero
  val dlBm       = rs1(C.SPM_DEALLOCATE_RS1_WAY_BITMAP_LSB + C.SPM_DEALLOCATE_RS1_WAY_BITMAP_WIDTH - 1, C.SPM_DEALLOCATE_RS1_WAY_BITMAP_LSB)
  val dlPreserve = rs1(C.SPM_DEALLOCATE_RS1_PRESERVE_LSB)
  val dlRestLsb  = math.max(C.SPM_DEALLOCATE_RS1_WAY_BITMAP_LSB + C.SPM_DEALLOCATE_RS1_WAY_BITMAP_WIDTH,
                            C.SPM_DEALLOCATE_RS1_PRESERVE_LSB + C.SPM_DEALLOCATE_RS1_PRESERVE_WIDTH)
  val dlIllegal  = (rs1 >> dlRestLsb) =/= 0.U || dlBm === 0.U || (dlBm & ~(wm.pad(dlBm.getWidth))) =/= 0.U
  val dlNoBack   = dlPreserve && st.backing === 0.U
  val dlNewMap   = wm & ~dlBm(c.nWays - 1, 0)
  // spm_config: the selector must equal a registry selector (full x[rs1]); unknown -> illegal
  val cfgKnown   = SpmCsrs.cfgSel.map { case (s, _) => rs1 === s.U }.reduce(_ || _)

  // ---------------------------------------------------------------- vector-op legality (VS checked at decode)
  // Masked spm_ld into v0 (vd == 0, vm == 0): the VPU rejects the equivalent vle<SEW>.v v0,(rs1),v0.t
  // (RVV reserved overlap) as illegal only after the LD (tag = 1) has converted / tagged the slot, so it is
  // made illegal here, before any sideband request. CacheFlex (TASK-8): this is now the ISA rule (ISA_ABI
  // §2 "Vector-access legality", registry 1.5.0 vector_access.mask_overlap) and the spike model agrees.
  // Masked spm_st with vs3 = v0 is legal (vs3 is a source) and executes.
  val ldV0Masked = isLd && inst(C.FMT_SPM_V_VM_LSB) === 0.U &&
                   inst(C.FMT_SPM_V_VD_VS3_LSB + C.FMT_SPM_V_VD_VS3_WIDTH - 1, C.FMT_SPM_V_VD_VS3_LSB) === 0.U
  val vIllegal = vcfg.vtype.vill || vcfg.vtype.vlmul_sign || vcfg.vtype.vlmul_mag =/= 0.U || vstartR =/= 0.U || ldV0Masked

  // ---------------------------------------------------------------- FSM
  private val stEnum = Enum(26)
  val sIdle = stEnum(0)
  val sDec = stEnum(1)
  val sCheck = stEnum(2)
  val sChk = stEnum(3)
  val sChkW = stEnum(4)
  val sLd = stEnum(5)
  val sLdW = stEnum(6)
  val sVpu = stEnum(7)
  val sStCol = stEnum(8)
  val sSt = stEnum(9)
  val sStW = stEnum(10)
  val sRegChk = stEnum(11)
  val sTlb = stEnum(12)
  val sCpF = stEnum(13)
  val sCpFW = stEnum(14)
  val sCpC = stEnum(15)
  val sCpCW = stEnum(16)
  val sWb = stEnum(17)
  val sWbW = stEnum(18)
  val sDl = stEnum(19)
  val sDlW = stEnum(20)
  val sResp = stEnum(21)
  val sXcpt = stEnum(22)
  val sDlChk = stEnum(23)    // CacheFlex (TASK-8): PRESERVE spill-target pre-check (DL_CHK pass)
  val sDlChkW = stEnum(24)
  val sDlTlb = stEnum(25)
  val state = RegInit(sIdle)

  val xCause   = Reg(UInt(io.xcpt.bits.cause.getWidth.W))
  val xTval    = Reg(UInt(xLen.W))
  val xFaultV  = Reg(Bool())
  val xFault   = Reg(UInt(C.SPM_CTL_FAULT_WIDTH.W))
  val respData = Reg(UInt(xLen.W))
  val pa       = Reg(UInt(c.paddrBits.W))
  val ldBuf    = Reg(UInt(vLen.W))
  val stBytes  = Reg(Vec(vlenb, UInt(8.W)))
  val stMask   = Reg(Vec(vlenb, Bool()))
  val dlBad    = Reg(Bool())                 // CacheFlex (TASK-8): some spill target is invalid
  val dlTgt    = Reg(UInt(c.paddrBits.W))    // spill target under the TLB PMA lookup (< 2^paddrBits)
  // CacheFlex (TASK-8, registry 1.6.0 spill_target_checks PMP_WRITE_PERMISSION): PMP write permission of
  // the spill target for the privilege mode EXECUTING the spm_deallocate: status.prv, never the
  // MPRV-effective dprv (the TLB's passthrough lookup uses PRV.S for PMP, so it cannot be used here).
  // rocket PMPChecker: unlocked entries bind only S/U, locked ones M too; no match -> allowed only in M.
  val dlPmp = Module(new freechips.rocketchip.rocket.PMPChecker(log2Ceil(slotBytes)))
  dlPmp.io.prv  := io.core.status.prv
  dlPmp.io.pmp  := io.core.pmp
  dlPmp.io.addr := dlTgt
  dlPmp.io.size := log2Ceil(slotBytes).U

  def raise(cause: UInt, tval: UInt, fcode: Option[UInt]): Unit = {
    xCause  := cause
    xTval   := tval
    xFaultV := fcode.isDefined.B
    xFault  := fcode.getOrElse(0.U)
    state   := sXcpt
  }
  def illegal(): Unit = raise(Causes.illegal_instruction.U, 0.U, None)
  def spmFaultRaise(code: UInt, tval: UInt): Unit = raise(C.CAUSE_SPM_FAULT.U, tval, Some(code))
  def complete(data: UInt): Unit = { respData := data; state := sResp }

  // ---------------------------------------------------------------- defaults
  io.req.ready := state === sIdle
  io.core.req.valid := false.B
  io.core.req.bits  := 0.U.asTypeOf(new SpmReq(c))
  io.core.req.bits.set    := set
  io.core.req.bits.way    := way
  io.core.req.bits.subOff := subOff
  io.core.req.bits.bytes  := bytes
  io.core.req.bits.last   := true.B   // Stage A: every op is one slot beat
  io.core.req.bits.owner  := st.owner
  io.core.resp.ready := false.B
  io.core.setFault.valid  := state === sXcpt && xFaultV   // spm_fault: code latched in spm_ctl.FAULT
  io.core.setFault.bits   := xFault
  io.core.setWayMap.valid := false.B
  io.core.setWayMap.bits  := 0.U
  io.core.cfgWrite.valid  := false.B
  io.core.cfgWrite.bits.sel  := rs1(SpmCsrs.cfgSelBits - 1, 0)
  io.core.cfgWrite.bits.data := r.rs2_data
  io.core.wbBusErr := false.B
  // CacheFlex (TASK-22): the L2 sweep of this spm_deallocate is in flight (the L2 progress pulse counts only then)
  io.core.dlPending := state === sDlChk || state === sDlChkW || state === sDlTlb || state === sDl || state === sDlW
  // fold va[63:vaddrBits] into bit vaddrBits like the scalar AGU (non-canonical stays non-canonical)
  val vaSign = Mux(va(vaddrBits - 1), ~va(xLen - 1, vaddrBits) === 0.U, va(xLen - 1, vaddrBits) =/= 0.U)
  io.core.tlbReq.valid := false.B
  io.core.tlbReq.bits  := DontCare
  io.core.tlbReq.bits.vaddr := Cat(vaSign, va(vaddrBits - 1, 0))
  io.core.tlbReq.bits.passthrough := false.B
  io.core.tlbReq.bits.size := lgBytes
  io.core.tlbReq.bits.cmd  := Mux(isCp, M_XRD, M_XWR)
  when (state === sDlTlb) {   // CacheFlex (TASK-8): spill target = physical address, PMA lookup only
    io.core.tlbReq.bits.vaddr := dlTgt
    io.core.tlbReq.bits.passthrough := true.B
    io.core.tlbReq.bits.size := log2Ceil(slotBytes).U
    io.core.tlbReq.bits.cmd  := M_XWR
  }
  io.core.tlbReq.bits.prv  := io.core.status.dprv
  io.core.tlbReq.bits.v    := io.core.status.dv
  io.vpuReq.valid := state === sVpu
  io.vpuReq.bits  := r
  io.ovi.ldData   := ldBuf
  io.ovi.stDone   := false.B

  val respUop = WireInit(r.uop)
  respUop.dst_rtype := Mux(r.uop.dst_rtype === RT_VEC, RT_X, r.uop.dst_rtype)
  respUop.uses_stq  := false.B
  io.resp.valid := state === sResp
  io.resp.bits  := DontCare
  io.resp.bits.uop  := respUop
  io.resp.bits.data := respData
  io.resp.bits.predicated   := false.B
  io.resp.bits.fflags.valid := false.B
  io.resp.bits.mxcpt.valid  := false.B
  io.resp.bits.sfence.valid := false.B

  io.xcpt.valid := state === sXcpt
  io.xcpt.bits.uop := r.uop
  io.xcpt.bits.cause := xCause
  io.xcpt.bits.badvaddr := xTval(coreMaxAddrBits - 1, 0)
  io.core.xcptTval.valid := state === sXcpt
  io.core.xcptTval.bits  := xTval

  switch (state) {
    is (sIdle) {
      when (io.req.fire) {
        r := io.req.bits
        vcfg := io.vconfig
        vstartR := io.vstart
        state := sDec
      }
    }
    is (sDec) {
      when (isVec) {
        // registry data_semantics.vector_access: vill / LMUL != 1 / vstart != 0 -> illegal;
        // vl == 0 -> no check, no access, no trap, but the instruction retires (and is counted)
        when (vIllegal) { illegal() }
          .elsewhen (vcfg.vl === 0.U) { complete(0.U) }
          .otherwise { state := sCheck }
      } .elsewhen (isBr) {
        state := sCheck
      } .elsewhen (isCfg) {
        when (!cfgKnown) { illegal() }
          .otherwise { io.core.cfgWrite.valid := true.B; complete(0.U) }   // == csrw of the selected CSR
      } .elsewhen (isAl) {
        when (!alLegal) { spmFaultRaise(C.L2_WAY_BITMAP_TRAP_FAULT.U, rs1) }
          .otherwise {
            io.core.setWayMap.valid := true.B   // no bulk flush: lazy conversion on first touch
            io.core.setWayMap.bits  := alNewMap
            complete(alNewMap)
          }
      } .elsewhen (isDl) {
        when (dlIllegal) { spmFaultRaise(C.SPM_FAULT_ILLEGAL_WAY_BITMAP.U, rs1) }
          .elsewhen (dlNoBack) { spmFaultRaise(C.SPM_FAULT_BACKING_INVALID.U, rs1) }
          .elsewhen (dlPreserve) { state := sDlChk }   // CacheFlex (TASK-8): spill targets first
          .otherwise { state := sDl }
      } .otherwise {
        illegal()   // unreachable: only CacheFlex patterns are routed here
      }
    }
    is (sCheck) {
      when (spmFault) { spmFaultRaise(spmFcode, off) }
        .otherwise { state := sChk }
    }
    // ---- owner check of the span (read-only, no L2 effect)
    is (sChk) {
      io.core.req.valid := true.B
      io.core.req.bits.kind := SpmKind.CHK
      when (io.core.req.fire) { state := sChkW }
    }
    is (sChkW) {
      io.core.resp.ready := true.B
      when (io.core.resp.fire) {
        when (io.core.resp.bits.status === SpmStatus.OWNER_FAULT) { spmFaultRaise(C.SPM_FAULT_OWNER.U, off) }
          .elsewhen (isLd) { state := sLd }
          .elsewhen (isSt) { state := sVpu }
          .otherwise { state := sRegChk }
      }
    }
    // ---- spm_ld: read the slot; the commit-gated TAG rides with the read (the op can no longer fault)
    is (sLd) {
      io.core.req.valid := true.B
      io.core.req.bits.kind := SpmKind.LD
      io.core.req.bits.tag  := true.B
      when (io.core.req.fire) { state := sLdW }
    }
    is (sLdW) {
      io.core.resp.ready := true.B
      when (io.core.resp.fire) {
        assert(io.core.resp.bits.status === SpmStatus.OK, "CacheFlex SPM unit: LD failed after a passing CHK")
        ldBuf := (io.core.resp.bits.data >> (subOff << 3))(vLen - 1, 0)
        state := sVpu
      }
    }
    // ---- hand the checked spm_ld / spm_st to the VPU
    is (sVpu) {
      when (io.vpuReq.fire) {
        stMask.foreach(_ := false.B)
        state := Mux(isSt, sStCol, sIdle)   // spm_ld completes through the VPU
      }
    }
    // ---- spm_st: collect the store-generator packets (active elements only; fake = masked-off run)
    is (sStCol) {
      when (io.ovi.stPkt.valid) {
        val pk = io.ovi.stPkt.bits
        val n  = 1.U << pk.size
        for (j <- 0 until vlenb) {
          val rel = j.U - pk.off
          when (!pk.fake && j.U >= pk.off && rel < n) {
            stBytes(j) := (pk.data >> (rel(log2Ceil(dmemBits / 8) - 1, 0) << 3))(7, 0)
            stMask(j)  := true.B
          }
        }
        when (pk.last) { state := sSt }
      }
    }
    is (sSt) {
      // slot-aligned data, byte mask = active-element bytes only (masked-off, tail and the rest of the
      // slot are preserved); PREPARE + TAG happen even when no byte is active (vl > 0 touched the slot)
      io.core.req.valid := true.B
      io.core.req.bits.kind := SpmKind.ST
      io.core.req.bits.data := (stBytes.asUInt << (subOff << 3))(slotBytes * 8 - 1, 0)
      io.core.req.bits.mask := (stMask.asUInt << subOff)(slotBytes - 1, 0)
      when (io.core.req.fire) { state := sStW }
    }
    is (sStW) {
      io.core.resp.ready := true.B
      when (io.core.resp.fire) {
        assert(io.core.resp.bits.status === SpmStatus.OK, "CacheFlex SPM unit: ST failed after a passing CHK")
        io.ovi.stDone := true.B
        state := sIdle   // spm_st completes through the VPU after memop_sync_end
      }
    }
    // ---- bridges: regular side, after every SPM-side check
    is (sRegChk) {
      when ((va & (bytes - 1.U)) =/= 0.U) {
        raise(Mux(isCp, Causes.misaligned_load.U, Causes.misaligned_store.U), va, None)
      } .otherwise { state := sTlb }
    }
    is (sTlb) {
      io.core.tlbReq.valid := true.B
      when (io.core.tlbReq.fire && !io.core.tlbResp.miss) {   // a miss is retried after the PTW refill
        val t  = io.core.tlbResp
        val pf = Mux(isCp, t.pf.ld, t.pf.st)
        val ae = Mux(isCp, t.ae.ld, t.ae.st)
        // without translation, an address above the physical address space is unmapped
        val unmapped = !io.core.vmEnabled && (va >> paddrBits) =/= 0.U
        val paHigh = if (paddrBits > c.paddrBits) (t.paddr >> c.paddrBits) =/= 0.U else false.B
        when (pf) {
          raise(Mux(isCp, Causes.load_page_fault.U, Causes.store_page_fault.U), va, None)
        } .elsewhen (unmapped || ae || !t.cacheable || paHigh) {
          // PMP / permission failure, or operand memory class not PMA-cacheable main memory (MMIO,
          // non-cacheable, unmapped): access fault before any side effect. Granules are naturally
          // aligned <= 64 B and never straddle a PMA region, so the first faulting byte is reg_va.
          raise(Mux(isCp, Causes.load_access.U, Causes.store_access.U), va, None)
        } .otherwise {
          pa := t.paddr(c.paddrBits - 1, 0)
          state := Mux(isCp, sCpF, sWb)
        }
      }
    }
    // ---- spm_cp: precise source fetch into the L2 staging entry, then install
    is (sCpF) {
      io.core.req.valid := true.B
      io.core.req.bits.kind := SpmKind.CP_FETCH
      io.core.req.bits.pa   := pa
      when (io.core.req.fire) { state := sCpFW }
    }
    is (sCpFW) {
      io.core.resp.ready := true.B
      when (io.core.resp.fire) {
        when (io.core.resp.bits.status === SpmStatus.BUS_ERROR) {
          // precise load access fault, zero SPM update (the L2 frees the staging entry);
          // tval = first byte of the failing beat (reg_va + its offset in the span)
          raise(Causes.load_access.U, va + (io.core.resp.bits.errAddr - pa), None)
        } .otherwise { state := sCpC }
      }
    }
    is (sCpC) {
      io.core.req.valid := true.B
      io.core.req.bits.kind := SpmKind.CP_COMMIT
      io.core.req.bits.mask := ~0.U(slotBytes.W)    // L2 writes mask & span(subOff, bytes)
      when (io.core.req.fire) { state := sCpCW }
    }
    is (sCpCW) {
      io.core.resp.ready := true.B
      when (io.core.resp.fire) {
        assert(io.core.resp.bits.status === SpmStatus.OK, "CacheFlex SPM unit: CP_COMMIT failed after a passing CHK")
        complete(0.U)
      }
    }
    // ---- spm_wb: coherent write; a destination bus error is post-commit (sticky flag + counter)
    is (sWb) {
      io.core.req.valid := true.B
      io.core.req.bits.kind := SpmKind.WB
      io.core.req.bits.pa   := pa
      when (io.core.req.fire) { state := sWbW }
    }
    is (sWbW) {
      io.core.resp.ready := true.B
      when (io.core.resp.fire) {
        assert(io.core.resp.bits.status =/= SpmStatus.OWNER_FAULT, "CacheFlex SPM unit: WB owner fault after a passing CHK")
        io.core.wbBusErr := io.core.resp.bits.status === SpmStatus.BUS_ERROR
        complete(0.U)
      }
    }
    // ---- CacheFlex (TASK-8) spm_deallocate PRESERVE: spill target validity before any effect.
    // DL_CHK streams the logical offset of each live slot owned by spm_ctl.OWNER_ID (req.owner) in the
    // returned ways (pre-dealloc WAY_MAP), then a terminator. Each target [backing + off, +64) must not
    // wrap past 2^64, must lie below 2^paddrBits (the L2 spill address width; never truncated) and must be
    // PMA-cacheable main memory (TLB passthrough lookup: cacheable implies a legal address) and must pass
    // PMP write permission for status.prv (dlPmp; spike: mmu_t::pmp_ok STORE, mode = state.prv). The
    // whole stream is drained before deciding; with no live
    // owned slot nothing is checked (spike semantics; backing == 0 was rejected in sDec).
    is (sDlChk) {
      io.core.req.valid := true.B
      io.core.req.bits.kind     := SpmKind.DL_CHK
      io.core.req.bits.wayMask  := dlBm(c.nWays - 1, 0)
      io.core.req.bits.preserve := true.B
      io.core.req.bits.wayMap   := wm
      when (io.core.req.fire) { dlBad := false.B; state := sDlChkW }
    }
    is (sDlChkW) {
      io.core.resp.ready := true.B
      when (io.core.resp.fire) {
        val tgt = st.backing +& io.core.resp.bits.off   // xLen + 1 bits: bit xLen = wrap past 2^64
        when (!io.core.resp.bits.live) {
          assert(io.core.resp.bits.last, "CacheFlex SPM unit: DL_CHK beat without offset is not the last")
          when (dlBad) { spmFaultRaise(C.SPM_FAULT_BACKING_INVALID.U, rs1) }   // zero effect
            .otherwise { state := sDl }
        } .elsewhen (!dlBad) {
          // targets are 64 B aligned (page-aligned backing + slot offset), so tgt < 2^paddrBits
          // implies the whole target is below 2^paddrBits
          when ((tgt >> math.min(c.paddrBits, paddrBits)) =/= 0.U) { dlBad := true.B }
            .otherwise { dlTgt := tgt(c.paddrBits - 1, 0); state := sDlTlb }
        }
      }
    }
    is (sDlTlb) {
      io.core.tlbReq.valid := true.B
      when (io.core.tlbReq.fire && !io.core.tlbResp.miss) {   // passthrough never misses
        when (!io.core.tlbResp.cacheable || !dlPmp.io.w) { dlBad := true.B }
        state := sDlChkW
      }
    }
    // ---- spm_deallocate: drain (no retained bridge records in Stage A), spill / wipe, return the ways
    is (sDl) {
      io.core.req.valid := true.B
      io.core.req.bits.kind     := SpmKind.DEALLOC
      io.core.req.bits.wayMask  := dlBm(c.nWays - 1, 0)
      io.core.req.bits.preserve := dlPreserve
      // CacheFlex (TASK-8): every spill target was proved < 2^paddrBits by the DL_CHK pass, so this
      // truncation never changes a target; owner (default above) = spm_ctl.OWNER_ID scopes the spill
      io.core.req.bits.pa       := st.backing(c.paddrBits - 1, 0)
      io.core.req.bits.wayMap   := wm
      when (io.core.req.fire) { state := sDlW }
    }
    is (sDlW) {
      io.core.resp.ready := true.B
      when (io.core.resp.fire) {
        io.core.setWayMap.valid := true.B
        io.core.setWayMap.bits  := dlNewMap
        // rd = remaining WAY_MAP | WB_BUS_ERR << 8; flag sampled after the drain and not cleared
        complete((dlNewMap.pad(C.SPM_DEALLOCATE_RD_WAY_MAP_WIDTH) << C.SPM_DEALLOCATE_RD_WAY_MAP_LSB) |
                 (st.wbBusErr.asUInt << C.SPM_DEALLOCATE_RD_WB_BUS_ERR_LSB))
      }
    }
    is (sResp) { state := sIdle }
    is (sXcpt) { state := sIdle }
  }

  // A VPU-reported exception (not expected for a checked vle/vse) flushes the op: forget it.
  when (io.exception && (state === sVpu || state === sStCol)) { state := sIdle }

  // Stage A invariants
  assert(!(io.exception && !(state === sIdle || state === sResp || state === sXcpt || state === sVpu || state === sStCol)),
    "CacheFlex SPM unit: pipeline exception while a CacheFlex op is in flight (it must be the only ROB entry)")
  assert(!(io.ovi.stPkt.valid && state =/= sStCol), "CacheFlex SPM unit: unexpected spm_st packet")
  assert(!(io.core.resp.valid && !io.core.resp.ready && state =/= sDlTlb), "CacheFlex SPM unit: unexpected L2 sideband response")
}

/** CacheFlex (TASK-8): SPM unit hookup in BoomCore (CF profiles only; called from core.scala). L2 sideband,
  * SPM CSR block update ports, the bridge TLB (own entries on the spare PTW port io.ptw_tlb, sfence like the
  * frontend), retired-instruction / conversion / wb-bus-error counter events, and the full XLEN tval of
  * SPM-unit exceptions (rob badvaddr is coreMaxAddrBits wide; the CF CSRFile keeps XLEN-wide mtval/stval). */
object SpmCoreHookup {
  def apply(core: BoomCore, edge: freechips.rocketchip.tilelink.TLEdgeOut)(implicit p: Parameters): Unit = {
    import freechips.rocketchip.rocket.PRV
    import cacheflex.contracts.{CacheFlexDecode => D}
    val sio = core.exe_units.vec_exe_unit.io.ovi.spm.get
    val l2  = core.io.spm.get
    val cf  = core.spm_csrs.get.io.cf.get
    val ev  = core.spm_csrs.get.io.events

    l2.req <> sio.req
    sio.resp <> l2.resp
    l2.wayMap := cf.state.wayMap
    sio.csr := cf.state
    sio.status := core.csr.io.status
    sio.pmp := core.csr.io.pmp   // CacheFlex (TASK-8): spill-target PMP check
    sio.vmEnabled := core.csr.io.ptbr.mode =/= 0.U && core.csr.io.status.dprv <= PRV.S.U
    cf.setFault  := sio.setFault
    cf.setWayMap := sio.setWayMap
    cf.cfgWrite  := sio.cfgWrite

    val spm_tlb = Module(new freechips.rocketchip.rocket.TLB(false, SpmUnit.lgMaxSize(core.vLen),
      freechips.rocketchip.rocket.TLBConfig(nSets = 1, nWays = 4))(edge, p))
    spm_tlb.io.req <> sio.tlbReq
    sio.tlbResp := spm_tlb.io.resp
    spm_tlb.io.sfence := core.io.ifu.sfence
    spm_tlb.io.kill := false.B
    core.io.ptw_tlb <> spm_tlb.io.ptw

    // counters: retired (committed) instructions only; a faulting op never commits
    def committed(pats: Seq[BitPat]): Bool = (0 until core.coreWidth).map(w => core.rob.io.commit.arch_valids(w) &&
      pats.map(_ === core.rob.io.commit.uops(w).inst).reduce(_||_)).reduce(_||_)
    ev.ld := committed(Seq(D.SPM_LD))
    ev.st := committed(Seq(D.SPM_ST))
    ev.cp := committed(Seq(D.SPM_CP, D.SPM_CP_V))
    ev.wb := committed(Seq(D.SPM_WB, D.SPM_WB_V))
    ev.convClean := l2.convClean
    ev.convDirty := l2.convDirty
    ev.wbBusErr  := sio.wbBusErr

    // CacheFlex (TASK-22): a 7-way PRESERVE spm_deallocate sits at the ROB head for ~10^5 cycles (DL_CHK +
    // DEALLOC sweeps of all 1024 sets, one coherent spill Put per live slot), far beyond BoomCore's
    // sim-only 2^hangBit no-commit watchdog. While its sweep is pending, every set the L2 completes
    // (SpmL2Port.progress) counts as forward progress and restarts the idle count; a stalled sweep sends no
    // pulse, so the watchdog still fires 2^hangBit cycles after the last completed set. CF only (this
    // hookup is not elaborated in BL), so BoomCore and the BL FIRRTL are unchanged.
    when (l2.progress && sio.dlPending) { core.idle_cycles := 0.U }

    val spm_tval   = Reg(UInt(core.xLen.W))
    val spm_tval_v = RegInit(false.B)
    when (sio.xcptTval.valid) {
      spm_tval   := sio.xcptTval.bits
      spm_tval_v := true.B
    } .elsewhen (core.csr.io.exception) {
      spm_tval_v := false.B
    }
    // the CF CSRFile keeps XLEN-wide mtval/stval: sign-extend the folded address exactly like the
    // BL CSRFile's sextTo on read, and give SPM-unit exceptions their full tval
    core.csr.io.tval := Mux(core.tval_valid,
      RegNext(Sext(core.encodeVirtualAddress(core.rob.io.com_xcpt.bits.badvaddr, core.rob.io.com_xcpt.bits.badvaddr), core.xLen)), 0.U)
    // full XLEN only for spm_fault (cause 24, ISA_ABI_SPEC.md §4); the SPM unit's regular-side faults
    // (bridge misaligned / page / access) use the same folded encoding as every other BL trap (HW-001..005)
    when (core.tval_valid && spm_tval_v) {
      core.csr.io.tval := Mux(core.csr.io.cause === C.CAUSE_SPM_FAULT.U, spm_tval,
        Sext(core.encodeVirtualAddress(spm_tval, spm_tval), core.xLen))
    }

  }
}

/** CacheFlex (TASK-8): spm_ld / spm_st data path inside OviWrapper (CF profiles only; called from
  * ovi_wrapper/ovi.scala). A checked spm_ld / spm_st (SpmUnit) is presented to the VPU as the unit-stride
  * vle<SEW>.v / vse<SEW>.v with the same vd/vs3 and vm (EEW = vtype.vsew, LMUL = 1 guaranteed by the SPM
  * unit), so the VPU, the vLSIQ and the load/store generators run unchanged with base = spm_off. While that
  * op is in flight (it is the only instruction in the ROB, so no other vector memory op is active) the
  * generator packets never reach the LSU: load packets are answered from the SPM unit's vlenb buffer (same
  * seq_id / mask echo as an LSU return), store packets go to the SPM unit, and memop_sync_end is generated
  * here (loads: after the last packet and every fake return; stores: after the SPM ST). */
object OviSpmPath {
  def apply(w: OviWrapper)(implicit p: Parameters): Unit = {
    val sio = w.io.spm.get
    val vLen = w.vLen
    val dmemW = w.lsuDmemWidth
    val vlenbLg = log2Ceil(vLen / 8)
    val dmemLg  = log2Ceil(dmemW / 8)
    val vpu = w.vpu

    // ---- instruction rewrite (standard RVV unit-stride encoding; SPM_V fields from the registry)
    val req_inst   = w.io.req.bits.uop.inst
    val req_is_spm = SpmDecode.isVecOp(req_inst)
    val req_is_st  = D.SPM_ST === req_inst
    val vsew       = w.io.vconfig.vtype.vsew
    val rvv_width  = Mux(vsew === 0.U, 0.U(3.W), Cat(1.U(1.W), vsew(1, 0)))   // e8 000, e16 101, e32 110, e64 111
    val spm_inst   = Cat(
      0.U(3.W),                                                                   // nf
      0.U(1.W),                                                                   // mew
      0.U(2.W),                                                                   // mop: unit stride
      req_inst(C.FMT_SPM_V_VM_LSB),                                               // vm
      0.U(5.W),                                                                   // lumop / sumop
      req_inst(C.FMT_SPM_V_RS1_LSB + C.FMT_SPM_V_RS1_WIDTH - 1, C.FMT_SPM_V_RS1_LSB),
      rvv_width,
      req_inst(C.FMT_SPM_V_VD_VS3_LSB + C.FMT_SPM_V_VD_VS3_WIDTH - 1, C.FMT_SPM_V_VD_VS3_LSB),
      Mux(req_is_st, "b0100111".U(7.W), "b0000111".U(7.W)))                       // STORE-FP / LOAD-FP

    vpu.io.issue_inst := Mux(req_is_spm, spm_inst, req_inst)
    val spm_issue = w.io.req.fire && req_is_spm && !vpu.io.issue_illegal
    when (spm_issue) {
      w.vLSIQueue.io.enq.valid := true.B
      w.vLSIQueue.io.enq.bits.req     := w.io.req.bits
      w.vLSIQueue.io.enq.bits.req.uop.inst := spm_inst
      w.vLSIQueue.io.enq.bits.vconfig := w.io.vconfig
      w.vLSIQueue.io.enq.bits.vxrm    := w.io.vxrm
      w.vLSIQueue.io.enq.bits.fcsr_rm := w.io.fcsr_rm
      w.vLSIQueue.io.enq.bits.vstart  := w.io.vstart
      w.sbIdQueue.io.enq.enq(w.next_sb_id)
    }

    // ---- SPM mode
    val spm_active  = RegInit(false.B)
    val spm_is_ld   = Reg(Bool())
    val spm_ld_last = Reg(Bool())
    val spm_sb      = Reg(UInt(5.W))

    val ld_pkt = w.loadGen.io.load_packet
    val st_pkt = w.storeGen.io.store_packet
    val fakeQ  = w.fakeLoadReturnQueue
    when (spm_active) {
      w.io.vGenIO.req.valid     := false.B
      w.io.vGenIO.reqHelp.valid := false.B
      ld_pkt.ready := fakeQ.io.enq.ready   // fake packets still use the fake return queue
      st_pkt.ready := true.B
    }
    val spm_ld_fire = spm_active && w.gen_active && w.gen_is_load && ld_pkt.fire
    val spm_ld_ret  = spm_ld_fire && !ld_pkt.bits.is_fake
    val spm_st_fire = spm_active && w.gen_active && !w.gen_is_load && st_pkt.fire

    // load return: highest priority (the LSU returns nothing while an SPM op is active)
    val ld_word = if (vLen > dmemW) {
      sio.ldData.asTypeOf(Vec(vLen / dmemW, UInt(dmemW.W)))(ld_pkt.bits.addr(vlenbLg - 1, dmemLg))
    } else sio.ldData
    when (spm_ld_ret) {
      vpu.io.load_valid      := true.B
      vpu.io.load_seq_id     := w.seq_id
      vpu.io.load_data       := Cat(0.U((w.oviWidth - dmemW).W), ld_word)
      vpu.io.load_mask_valid := ld_pkt.bits.mask_valid
      vpu.io.load_mask       := ld_pkt.bits.mask_data(31, 0)   // same truncation as the LSU echo
      fakeQ.io.deq.ready := false.B
      w.lsuFakeRetQueue.io.deq.ready := false.B
    }

    // store packets to the SPM unit (right-aligned data, log2 size)
    sio.stPkt.valid     := spm_st_fire
    sio.stPkt.bits.off  := st_pkt.bits.addr(vlenbLg - 1, 0)
    sio.stPkt.bits.data := st_pkt.bits.data
    sio.stPkt.bits.size := st_pkt.bits.mem_size
    sio.stPkt.bits.fake := st_pkt.bits.is_fake
    sio.stPkt.bits.last := st_pkt.bits.last

    when (spm_ld_fire) {
      spm_sb := ld_pkt.bits.sb_id
      when (ld_pkt.bits.last) { spm_ld_last := true.B }
    }
    when (spm_st_fire) { spm_sb := st_pkt.bits.sb_id }

    val spm_end = spm_active && Mux(spm_is_ld, spm_ld_last && fakeQ.io.count === 0.U, sio.stDone)
    when (spm_end) {
      vpu.io.memop_sync_end := true.B
      vpu.io.memop_sb_id    := spm_sb
      spm_active := false.B
    }
    when (spm_issue) {
      spm_active  := true.B
      spm_is_ld   := !req_is_st
      spm_ld_last := false.B
    }
    when (w.io.core.exception) { spm_active := false.B }

    assert(!(spm_active && w.io.vGenIO.resp.valid), "CacheFlex: LSU vector response while an SPM op is active")
    assert(!(spm_active && spm_issue), "CacheFlex: second SPM op issued while one is active")
    assert(!(sio.stDone && !(spm_active && !spm_is_ld)), "CacheFlex: SPM ST done without an active spm_st")
  }
}

/* CacheFlex (TASK-8) "B12" (pre-existing Ocelot VPU bug, worked around in CF profiles only by
 * OviReqQueue(nonSpeculative = true) in execution-units/ovi.scala): a wrong-path vector instruction with a
 * reserved encoding (seen: vwaddu.vv v5,v17,v24 at LMUL=1, odd vd for EMUL=2; OPIVV funct6=000001) that
 * reaches the VPU speculatively (non-memory vector ops bypass the PNR) and is then killed wedges the VPU:
 * no later instruction completes ("Pipeline has hung"). CacheFlex tests take many traps whose
 * mispredicted returns fetch such words. With nonSpeculative every vector request waits for the PNR (as
 * loads/stores always do), so the VPU never sees a request that can still be killed. */
