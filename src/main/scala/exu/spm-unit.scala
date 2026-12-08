//******************************************************************************
// CacheFlex: core-side SPM unit (specs/ISA_ABI_SPEC.md §1-§4.1, specs/MICROARCH_RTL_SPEC.md §3,
// contracts/interface_registry.json). Ported from the VLEN=128 Stage-A implementation and adapted to
// ISA_ABI v2 and VLEN = 256 / 512 / 1024.
//------------------------------------------------------------------------------
// Elaborated ONLY when p(CacheFlexKey) is defined (CacheFlexVLEN*Config); SmallBobcat* builds contain
// none of this file's hardware.
//
// Stage A execution model (non-speculative, one op at a time):
//  * All seven CacheFlex instructions decode as is_unique (SpmDecode below): dispatch waits for an empty
//    ROB, an empty STQ and an ordered dcache (core.scala wait_for_empty_pipeline), and no younger
//    instruction dispatches until the CacheFlex op leaves the ROB (rob.scala s_wait_till_empty). When the
//    op reaches this unit it is the only instruction in the ROB: it cannot be squashed by a branch or an
//    older exception, and no interrupt can be taken in front of it. It either raises its own exception
//    or commits.
//  * Every precise check completes before the first effect-bearing sideband request (LD, ST, CP_COMMIT,
//    WB, DEALLOC) or SPM CSR update, so a faulting instruction has zero effect. The order is the
//    registry's spm_fault.check_order:
//      spm_ld/st : illegal-instruction (vill, LMUL != 1, spm_ld vm=0 && vd=v0) -> NOT_ENABLED ->
//                  MISALIGNED(spm_off % vlenb) -> OUT_OF_BOUNDS
//      spm_cp/wb : NOT_ENABLED -> MISALIGNED(spm_off % 64) -> MISALIGNED(reg_addr % 64) ->
//                  OUT_OF_BOUNDS, then the regular-side TLB/PMP/PMA checks on reg_addr (standard
//                  page / access faults)
//      spm_alloc : (U-mode illegal at decode) -> BAD_BITMAP
//      spm_dealloc: (U-mode illegal at decode) -> BAD_BITMAP -> BACKING_INVALID (preserve only)
//      spm_config: (U-mode illegal at decode) -> reserved selector illegal-instruction
//  * spm_ld / spm_st: after the checks, the touched slot(s) are accessed with one sideband op of
//    ceil(vlenb / 64) beats (VLEN=256: one 32 B sub-slot beat; 512: one 64 B beat; 1024: two beats, set
//    and set+1 of the same way). spm_ld reads with tag=1 (lazy conversion) into a vlenb buffer, then the
//    op is handed to the VPU, which OviWrapper presents as vle<SEW>.v (vl / vstart / vm honoured by the
//    VPU, data served from the buffer). spm_st is handed to the VPU as vse<SEW>.v, its store-generator
//    packets are collected here and one ST op (active-byte masks) converts and writes the slot(s). With
//    vl == 0 or vstart >= vl no element is active: the checks and the conversion of every touched slot
//    still happen (ST with an all-zero mask), and the op completes here without the VPU.
//  * spm_cp / spm_wb / spm_config / spm_allocate / spm_deallocate execute completely here.
//  * spm_deallocate PRESERVE: a read-only DL_CHK pass streams the logical offset of every live slot
//    owned by spm_ctl.OWNER_ID in the returned ways; each spill target [backing + off, +64) is checked
//    (no 2^64 wrap, below 2^paddrBits, PMA-cacheable main memory through the bridge TLB in passthrough
//    mode, PMP write permission for the executing privilege mode) before the DEALLOC is sent; any bad
//    target -> spm_fault BACKING_INVALID with zero effect.
// Every encoding, field, fault code, cause and geometry value comes from the generated object
// cacheflex.CacheFlexParams (hw/generated/CacheFlexParams.scala).
//******************************************************************************

package boom.exu

import chisel3._
import chisel3.util._

import org.chipsalliance.cde.config.Parameters
import freechips.rocketchip.rocket.{VConfig, MStatus, TLBReq, TLBResp, Causes, CSR, PRV}
import freechips.rocketchip.util.uintToBitPat
import freechips.rocketchip.cacheflex._
import _root_.cacheflex.{CacheFlexParams => P}

import FUConstants._
import boom.common._
import boom.util._

object SpmUnit {
  /** log2 of the largest TLB request (one bridge slot) */
  def lgMaxSize: Int = log2Ceil(P.BRIDGE_BYTES)
  /** standard RISC-V R-type fields (not registry values) */
  def rdField(inst: UInt): UInt = inst(11, 7)
  def rs1Field(inst: UInt): UInt = inst(19, 15)
  def opcodeField(inst: UInt): UInt = inst(6, 0)
}

/** Decode patterns of the seven CacheFlex instructions, built only from the generated bit patterns. */
object SpmPats {
  val CONFIG     = BitPat(P.SPM_CONFIG_BITPAT)
  val ALLOCATE   = BitPat(P.SPM_ALLOCATE_BITPAT)
  val DEALLOCATE = BitPat(P.SPM_DEALLOCATE_BITPAT)
  val LD         = BitPat(P.SPM_LD_BITPAT)
  val ST         = BitPat(P.SPM_ST_BITPAT)
  val CP         = BitPat(P.SPM_CP_BITPAT)
  val WB         = BitPat(P.SPM_WB_BITPAT)
}

/** CacheFlex: decode rows of the seven CacheFlex instructions. Added to the BOOM decode table only when
  * CacheFlexKey is defined. All are is_unique; spm_ld/spm_st are is_vec (mstatus.VS == Off -> illegal at
  * decode), the bridges and management ops are scalar. Any other funct7 / funct6 / fixed-field value does
  * not match a pattern and decodes as illegal-instruction. */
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
    SpmPats.LD          ->List(Y, N, X, uopVEC,      IQT_VEC, FU_VEC, RT_VEC, RT_FIX, RT_X,   N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, Y),
    SpmPats.ST          ->List(Y, N, X, uopVEC,      IQT_VEC, FU_VEC, RT_X,   RT_FIX, RT_X,   N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, Y),
    SpmPats.CP          ->List(Y, N, X, uopNOP,      IQT_VEC, FU_VEC, RT_X,   RT_FIX, RT_FIX, N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, N),
    SpmPats.WB          ->List(Y, N, X, uopNOP,      IQT_VEC, FU_VEC, RT_X,   RT_FIX, RT_FIX, N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, N),
    SpmPats.CONFIG      ->List(Y, N, X, uopNOP,      IQT_VEC, FU_VEC, RT_X,   RT_FIX, RT_FIX, N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, N),
    SpmPats.ALLOCATE    ->List(Y, N, X, uopNOP,      IQT_VEC, FU_VEC, RT_FIX, RT_FIX, RT_X,   N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, N),
    SpmPats.DEALLOCATE  ->List(Y, N, X, uopNOP,      IQT_VEC, FU_VEC, RT_FIX, RT_FIX, RT_X,   N, IS_X,     N, N, N, N, N, M_X,   0.U, N, N, N, Y, N, CSR.N, N))

  /** management op (S/M only, registry privilege "S") */
  def isMgmt(inst: UInt): Bool = SpmPats.CONFIG === inst || SpmPats.ALLOCATE === inst || SpmPats.DEALLOCATE === inst
  def mgmtMinPriv: Int = {
    require(P.SPM_CONFIG_PRIVILEGED && P.SPM_ALLOCATE_PRIVILEGED && P.SPM_DEALLOCATE_PRIVILEGED)
    require(!P.SPM_LD_PRIVILEGED && !P.SPM_ST_PRIVILEGED && !P.SPM_CP_PRIVILEGED && !P.SPM_WB_PRIVILEGED)
    PRV.S
  }
  /** Rows appended to the BOOM decode table: the CacheFlex rows in CF profiles, nothing otherwise. */
  def tableFor(usingVector: Boolean, usingRoCC: Boolean)(implicit p: Parameters): Array[(BitPat, List[BitPat])] =
    if (p(CacheFlexKey).isDefined) {
      require(usingVector, "CacheFlex needs the vector unit")
      // ISA_ABI_SPEC.md §1: CacheFlex owns custom-0/custom-1 in CacheFlex configs, which must not build a
      // RoCC accelerator (BuildRoCC empty).
      require(!usingRoCC, "CacheFlex: CacheFlexVLEN* configs must not instantiate RoCC accelerators")
      table
    } else Array()
  /** Decode-time illegal-instruction term: management ops below S-mode are illegal (CF profiles only;
    * returns `ill` itself otherwise, so no hardware is added). */
  def illegalOr(ill: Bool, inst: UInt, status: MStatus)(implicit p: Parameters): Bool =
    if (p(CacheFlexKey).isDefined) ill || (isMgmt(inst) && status.prv < mgmtMinPriv.U) else ill
  /** spm_ld / spm_st */
  def isVecOp(inst: UInt): Bool = SpmPats.LD === inst || SpmPats.ST === inst
  /** custom-0 / custom-1 opcode: only CacheFlex ops decode legally there in a CF core */
  def isSpmOpcode(inst: UInt): Bool =
    SpmUnit.opcodeField(inst) === P.OPCODE_CUSTOM0.U || SpmUnit.opcodeField(inst) === P.OPCODE_CUSTOM1.U
}

/** Core-facing IO of the SPM unit (carried through OviWrapperCoreIO.spm to exu/core.scala). */
class SpmUnitCoreIO(val c: CacheFlexHwParams)(implicit p: Parameters) extends BoomBundle
{
  val req       = Decoupled(new SpmReq(c))            // L2 sideband requests
  val resp      = Flipped(Decoupled(new SpmResp(c)))  // L2 sideband responses
  val csr       = Input(new SpmCsrState(c))
  val status    = Input(new MStatus)
  val vmEnabled = Input(Bool())                       // data accesses are translated (satp != Bare, dprv <= S)
  val setFault  = Output(Valid(UInt(P.TVAL_SUBCODE_WIDTH.W)))   // spm_fault subcode -> spm_ctl.FAULT_FLAGS
  val setWayMap = Output(Valid(UInt(c.nWays.W)))
  val cfgWrite  = Output(Valid(new SpmCfgWrite))
  val pendingBridges = Output(UInt(P.SPM_STATUS_PENDING_BRIDGE_WIDTH.W))
  val tlbReq    = Decoupled(new TLBReq(SpmUnit.lgMaxSize))
  val tlbResp   = Input(new TLBResp)
  val xcptTval  = Output(Valid(UInt(xLen.W)))         // full 64-bit tval of an exception raised here
  val pmp       = Input(Vec(nPMPs, new freechips.rocketchip.rocket.PMP)) // spill-target PMP
  val dlPending = Output(Bool())                      // spm_deallocate DL_CHK / DEALLOC sweep pending
  val busy      = Output(Bool())                      // a CacheFlex op is in flight in the unit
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

class SpmUnit(val c: CacheFlexHwParams)(implicit p: Parameters) extends BoomModule
  with freechips.rocketchip.rocket.constants.MemoryOpConstants
{
  val vlenb = vLen / 8
  val slotBytes = P.L2_SLOT_BYTES
  val slotW = slotBytes * 8
  // registry profile of this VLEN (throws for an unsupported VLEN)
  val prof = P.profileForVlen(vLen)
  require(prof.vlenb == vlenb && prof.ldstSpanBytes == vlenb)
  // sideband beats per spm_ld / spm_st op: one per touched 64 B slot (pinned SpmPort multi-slot protocol)
  val nBeats = prof.slotsTouchedPerLdst
  require(nBeats == math.max(1, vlenb / slotBytes) && (vlenb <= slotBytes || vlenb % slotBytes == 0))
  require(vlenb < (1 << 9), "SpmReq.bytes is 9 bits wide")
  require(c.slotBytes == slotBytes && c.nWays == P.L2_WAYS && c.nSets == P.L2_SETS)
  require(c.nSets * slotBytes == P.L2_WAY_BYTES && P.L2_LINE_BYTES == slotBytes)
  require(P.BRIDGE_BYTES == slotBytes && P.BRIDGE_SLOTS_PER_OP == 1 && P.SPM_BRIDGE_SPAN == P.BRIDGE_BYTES &&
          P.BRIDGE_SPM_OFF_ALIGN == P.SPM_BRIDGE_SPAN && P.BRIDGE_REG_ADDR_ALIGN == P.BRIDGE_BYTES)
  require(P.DEALLOC_BITMAP_LSB == 0 && P.DEALLOC_BITMAP_WIDTH >= c.nWays &&
          P.DEALLOC_PRESERVE_BIT >= P.DEALLOC_BITMAP_LSB + P.DEALLOC_BITMAP_WIDTH)
  require(P.TVAL_OPERAND_LSB == 0 && P.TVAL_SUBCODE_LSB == P.TVAL_OPERAND_WIDTH &&
          P.TVAL_SUBCODE_LSB + P.TVAL_SUBCODE_WIDTH == xLen)
  require(P.SPM_FAULT_MEDELEG_BIT == P.SPM_FAULT_CAUSE)
  require(P.L2_MAX_SPM_WAYS == c.nWays - P.L2_MIN_CACHE_WAYS)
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
  val isLd  = SpmPats.LD === inst
  val isSt  = SpmPats.ST === inst
  val isCp  = SpmPats.CP === inst
  val isWb  = SpmPats.WB === inst
  val isCfg = SpmPats.CONFIG === inst
  val isAl  = SpmPats.ALLOCATE === inst
  val isDl  = SpmPats.DEALLOCATE === inst
  val isVec = isLd || isSt
  val isBr  = isCp || isWb

  // operands (spm_cp rs1 = reg_addr rs2 = spm_off; spm_wb rs1 = spm_off rs2 = reg_addr)
  val off   = Mux(isCp, r.rs2_data, r.rs1_data)
  val va    = Mux(isCp, r.rs1_data, r.rs2_data)
  // access span S (= spm_off alignment): vlenb for spm_ld/st (LMUL = 1), one 64 B slot for bridges
  val bytes = Mux(isVec, vlenb.U, P.SPM_BRIDGE_SPAN.U)

  val st = io.core.csr
  val vcfg = Reg(new VConfig())
  val vstartR = Reg(UInt(log2Ceil(vLen + 1).W))

  // ---------------------------------------------------------------- slot mapping (access_rules
  // logical_to_physical): slot = off/64; rank = slot/sets; set = slot%sets; physical way = rank-th set bit
  // (ascending) of WAY_MAP. Meaningful only after the bounds check.
  val slot    = off >> log2Ceil(slotBytes)
  val set     = slot(c.setBits - 1, 0)
  val rank    = (slot >> c.setBits)(log2Ceil(c.nWays + 1) - 1, 0)
  val wayOH   = VecInit((0 until c.nWays).map { w =>
    st.wayMap(w) && PopCount(st.wayMap & ((1 << w) - 1).U(c.nWays.W)) === rank }).asUInt
  val way     = OHToUInt(wayOH)
  val subOff  = off(log2Ceil(slotBytes) - 1, 0)   // non-zero only for VLEN=256 (32 B sub-slot)

  // ---------------------------------------------------------------- SPM-side checks (check_order)
  // legal iff off % S == 0 && base <= off && off + S <= bound && off + S <= popcount(WAY_MAP) * way_bytes,
  // in exact (non-wrapping) arithmetic: end is xLen + 1 bits wide.
  val end       = off +& bytes
  val cap       = PopCount(st.wayMap) << log2Ceil(P.L2_WAY_BYTES)
  val fNotEn    = !st.en
  val fMisOff   = (off & (bytes - 1.U)) =/= 0.U
  val fMisReg   = isBr && (va & (P.BRIDGE_REG_ADDR_ALIGN - 1).U) =/= 0.U
  val fOob      = off < st.base || end > st.bound || end > cap
  val spmFault  = fNotEn || fMisOff || fMisReg || fOob
  val spmFcode  = PriorityMux(Seq(
    fNotEn  -> P.SPM_FAULT_NOT_ENABLED.U,
    fMisOff -> P.SPM_FAULT_MISALIGNED.U,
    fMisReg -> P.SPM_FAULT_MISALIGNED.U,
    true.B  -> P.SPM_FAULT_OUT_OF_BOUNDS.U))
  // operand: spm_off, except MISALIGNED(reg_addr) which reports reg_addr
  val spmFopnd  = Mux(!fNotEn && !fMisOff && fMisReg, va, off)

  // ---------------------------------------------------------------- management-op legality
  val rs1 = r.rs1_data
  val wm  = st.wayMap
  // spm_allocate: rs1 != 0, rs1 < (1 << nWays), disjoint from WAY_MAP, popcount(WAY_MAP | rs1) <= nWays - 1
  val alNewMap = wm | rs1(c.nWays - 1, 0)
  val alLegal  = rs1 =/= 0.U && (rs1 >> c.nWays) === 0.U && (rs1(c.nWays - 1, 0) & wm) === 0.U &&
                 PopCount(alNewMap) <= P.L2_MAX_SPM_WAYS.U
  // spm_deallocate: bitmap a non-empty subset of WAY_MAP, rs1 bits above PRESERVE zero
  val dlBm       = rs1(P.DEALLOC_BITMAP_LSB + P.DEALLOC_BITMAP_WIDTH - 1, P.DEALLOC_BITMAP_LSB)
  val dlPreserve = rs1(P.DEALLOC_PRESERVE_BIT)
  val dlIllegal  = (rs1 >> (P.DEALLOC_PRESERVE_BIT + 1)) =/= 0.U || dlBm === 0.U ||
                   (dlBm & ~(wm.pad(dlBm.getWidth))) =/= 0.U
  // preserve: spm_backing_ptr must be non-zero and 64 B aligned (spill targets checked by DL_CHK)
  val dlBackBad  = st.backing === 0.U || (st.backing & (slotBytes - 1).U) =/= 0.U
  val dlNewMap   = wm & ~dlBm(c.nWays - 1, 0)
  // spm_config: the selector must equal a registry selector (full x[rs1]); reserved -> illegal
  val cfgKnown   = SpmCsrs.cfgSel.map { case (s, _) => rs1 === s.U }.reduce(_ || _)

  // ---------------------------------------------------------------- vector-op legality (VS checked at decode)
  // vtype.vill, LMUL != 1 (spm_ld/spm_st are defined for LMUL = 1 only) and masked spm_ld into v0
  // raise illegal-instruction before any side effect. Masked spm_st with vs3 = v0 is legal.
  // vstart is honoured (by the VPU's vle / vse), never illegal.
  val ldV0Masked = isLd && !inst(P.INSN_VM_BIT) && SpmUnit.rdField(inst) === 0.U
  val vIllegal = vcfg.vtype.vill || vcfg.vtype.vlmul_sign || vcfg.vtype.vlmul_mag =/= 0.U || ldV0Masked
  // no active body element: checks and conversion still happen, no data change, no VPU
  val noData = vcfg.vl === 0.U || vstartR >= vcfg.vl

  // ---------------------------------------------------------------- FSM
  val (sIdle :: sDec :: sCheck :: sSlot :: sVpu :: sStCol :: sTlb :: sCpF :: sCpFW :: sCpC :: sCpCW ::
      sWb :: sWbW :: sDl :: sDlW :: sResp :: sXcpt :: sDlChk :: sDlChkW :: sDlTlb :: Nil) = Enum(20)
  val state = RegInit(sIdle)

  val xCause   = Reg(UInt(io.xcpt.bits.cause.getWidth.W))
  val xTval    = Reg(UInt(xLen.W))
  val xFaultV  = Reg(Bool())
  val xFault   = Reg(UInt(P.TVAL_SUBCODE_WIDTH.W))
  val respData = Reg(UInt(xLen.W))
  val pa       = Reg(UInt(c.paddrBits.W))
  val ldBufV   = Reg(Vec(nBeats, UInt(math.min(vLen, slotW).W)))   // spm_ld data, beat b = slot b
  val stBytes  = Reg(Vec(vlenb, UInt(8.W)))
  val stMask   = Reg(Vec(vlenb, Bool()))
  val beatBits = log2Ceil(nBeats + 1)
  val reqBeat  = Reg(UInt(beatBits.W))       // sideband beats sent / responses received (sSlot)
  val rspBeat  = Reg(UInt(beatBits.W))
  val dlBad    = Reg(Bool())                 // some spill target is invalid
  val dlTgt    = Reg(UInt(c.paddrBits.W))    // spill target under the TLB PMA lookup (< 2^paddrBits)
  // PMP write permission of the spill target for the privilege mode EXECUTING the spm_deallocate:
  // status.prv, never the MPRV-effective dprv (the TLB's passthrough lookup uses PRV.S for PMP).
  // rocket PMPChecker: unlocked entries bind only S/U, locked ones M too; no match -> allowed only in M.
  val dlPmp = Module(new freechips.rocketchip.rocket.PMPChecker(log2Ceil(slotBytes)))
  dlPmp.io.prv  := io.core.status.prv
  dlPmp.io.pmp  := io.core.pmp
  dlPmp.io.addr := dlTgt
  dlPmp.io.size := log2Ceil(slotBytes).U

  def beatSel[T <: Data](v: Vec[T], b: UInt): T = if (nBeats == 1) v(0) else v(b(log2Ceil(nBeats) - 1, 0))

  /** tval of an spm_fault: {subcode[63:56], operand[55:0]} */
  def faultTval(code: UInt, operand: UInt): UInt =
    Cat(code.pad(P.TVAL_SUBCODE_WIDTH)(P.TVAL_SUBCODE_WIDTH - 1, 0), operand(P.TVAL_OPERAND_WIDTH - 1, 0))
  def raise(cause: UInt, tval: UInt, fcode: Option[UInt]): Unit = {
    xCause  := cause
    xTval   := tval
    xFaultV := fcode.isDefined.B
    xFault  := fcode.getOrElse(0.U)
    state   := sXcpt
  }
  def illegal(): Unit = raise(Causes.illegal_instruction.U, 0.U, None)
  def spmFaultRaise(code: UInt, operand: UInt): Unit = raise(P.SPM_FAULT_CAUSE.U, faultTval(code, operand), Some(code))
  def complete(data: UInt): Unit = { respData := data; state := sResp }
  def startSlot(): Unit = { reqBeat := 0.U; rspBeat := 0.U; state := sSlot }

  // ---------------------------------------------------------------- spm_st beat data / masks
  val stDataAll = stBytes.asUInt
  val stMaskAll = stMask.asUInt
  val stBeatData: UInt =
    if (vlenb >= slotBytes) beatSel(stDataAll.asTypeOf(Vec(nBeats, UInt(slotW.W))), reqBeat)
    else (stDataAll.pad(slotW) << (subOff << 3))(slotW - 1, 0)
  val stBeatMask: UInt =
    if (vlenb >= slotBytes) beatSel(stMaskAll.asTypeOf(Vec(nBeats, UInt(slotBytes.W))), reqBeat)
    else (stMaskAll.pad(slotBytes) << subOff)(slotBytes - 1, 0)

  // ---------------------------------------------------------------- defaults
  io.req.ready := state === sIdle
  io.core.req.valid := false.B
  io.core.req.bits  := 0.U.asTypeOf(new SpmReq(c))
  io.core.req.bits.set    := set
  io.core.req.bits.way    := way
  io.core.req.bits.subOff := subOff
  io.core.req.bits.bytes  := bytes
  io.core.req.bits.last   := true.B   // single-beat ops; sSlot overrides for multi-slot spm_ld/spm_st
  io.core.req.bits.owner  := st.owner
  io.core.resp.ready := false.B
  io.core.setFault.valid  := state === sXcpt && xFaultV   // spm_fault: sets spm_ctl.FAULT_FLAGS bit (code - 1)
  io.core.setFault.bits   := xFault
  io.core.setWayMap.valid := false.B
  io.core.setWayMap.bits  := 0.U
  io.core.cfgWrite.valid  := false.B
  io.core.cfgWrite.bits.sel  := rs1(SpmCsrs.cfgSelBits - 1, 0)
  io.core.cfgWrite.bits.data := r.rs2_data
  val bridgeBusy = isBr && Seq(sTlb, sCpF, sCpFW, sCpC, sCpCW, sWb, sWbW).map(_ === state).reduce(_ || _)
  io.core.pendingBridges := bridgeBusy.asUInt
  // the L2 sweep of this spm_deallocate is in flight (the L2 progress pulse counts only then)
  io.core.dlPending := Seq(sDlChk, sDlChkW, sDlTlb, sDl, sDlW).map(_ === state).reduce(_ || _)
  io.core.busy := state =/= sIdle
  // fold va[63:vaddrBits] into bit vaddrBits like the scalar AGU (non-canonical stays non-canonical)
  val vaSign = Mux(va(vaddrBits - 1), ~va(xLen - 1, vaddrBits) === 0.U, va(xLen - 1, vaddrBits) =/= 0.U)
  io.core.tlbReq.valid := false.B
  io.core.tlbReq.bits  := DontCare
  io.core.tlbReq.bits.vaddr := Cat(vaSign, va(vaddrBits - 1, 0))
  io.core.tlbReq.bits.passthrough := false.B
  io.core.tlbReq.bits.size := log2Ceil(P.BRIDGE_BYTES).U
  io.core.tlbReq.bits.cmd  := Mux(isCp, M_XRD, M_XWR)
  when (state === sDlTlb) {   // spill target = physical address: PMA (+ PMP) lookup, no translation
    io.core.tlbReq.bits.vaddr := dlTgt
    // Passthrough makes the TLB check PMP at S privilege (rocket TLB mpu_priv). Without translation the
    // request is already physical, so skip passthrough and let the TLB check PMA write permission and PMP
    // at the executing privilege (e.g. M-mode with no PMP entries). With translation on, dprv is S, which
    // is exactly what passthrough checks.
    io.core.tlbReq.bits.passthrough := io.core.vmEnabled
    io.core.tlbReq.bits.size := log2Ceil(slotBytes).U
    io.core.tlbReq.bits.cmd  := M_XWR
  }
  io.core.tlbReq.bits.prv  := io.core.status.dprv
  io.core.tlbReq.bits.v    := io.core.status.dv
  io.vpuReq.valid := state === sVpu
  io.vpuReq.bits  := r
  io.ovi.ldData   := ldBufV.asUInt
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
        when (vIllegal) { illegal() } .otherwise { state := sCheck }
      } .elsewhen (isBr) {
        state := sCheck
      } .elsewhen (isCfg) {
        when (!cfgKnown) { illegal() }
          .otherwise { io.core.cfgWrite.valid := true.B; complete(0.U) }   // == CSR write of the selected CSR
      } .elsewhen (isAl) {
        when (!alLegal) { spmFaultRaise(P.SPM_FAULT_BAD_BITMAP.U, rs1) }
          .otherwise {
            io.core.setWayMap.valid := true.B   // no bulk flush: lazy conversion on first touch
            io.core.setWayMap.bits  := alNewMap
            complete(alNewMap)                  // rd = new WAY_MAP
          }
      } .elsewhen (isDl) {
        when (dlIllegal) { spmFaultRaise(P.SPM_FAULT_BAD_BITMAP.U, rs1) }
          .elsewhen (dlPreserve && dlBackBad) { spmFaultRaise(P.SPM_FAULT_BACKING_INVALID.U, st.backing) }
          .elsewhen (dlPreserve) { state := sDlChk }   // spill targets first
          .otherwise { state := sDl }
      } .otherwise {
        illegal()   // unreachable: only CacheFlex patterns are routed here
      }
    }
    is (sCheck) {
      when (spmFault) { spmFaultRaise(spmFcode, spmFopnd) }
        .elsewhen (isLd) { startSlot() }                                  // LD (tag = 1) of every touched slot
        .elsewhen (isSt) {
          stMask.foreach(_ := false.B)
          when (noData) { startSlot() }                                   // ST with an all-zero mask: convert only
            .otherwise { state := sVpu }
        }
        .otherwise { state := sTlb }                                      // bridges: regular side
    }
    // ---- spm_ld / spm_st: one sideband op of nBeats beats (set, set + 1, ... of the same way)
    is (sSlot) {
      io.core.req.valid := reqBeat =/= nBeats.U
      io.core.req.bits.kind := Mux(isLd, SpmKind.LD, SpmKind.ST)
      io.core.req.bits.tag  := isLd   // spm_ld: commit-gated conversion rides with the read
      io.core.req.bits.set  := (set +& reqBeat)(c.setBits - 1, 0)
      io.core.req.bits.last := reqBeat === (nBeats - 1).U
      io.core.req.bits.data := Mux(isSt, stBeatData, 0.U)
      io.core.req.bits.mask := Mux(isSt, stBeatMask, 0.U)   // active-element bytes only
      when (io.core.req.fire) { reqBeat := reqBeat + 1.U }
      io.core.resp.ready := true.B
      when (io.core.resp.fire) {
        assert(io.core.resp.bits.status === SpmStatus.OK, "CacheFlex SPM unit: LD/ST failed after passing checks")
        assert(io.core.resp.bits.last === (rspBeat === (nBeats - 1).U), "CacheFlex SPM unit: LD/ST resp.last mismatch")
        assert(rspBeat =/= reqBeat || io.core.req.fire, "CacheFlex SPM unit: LD/ST response without a request beat")
        if (vlenb >= slotBytes) {
          when (isLd) { beatSel(ldBufV, rspBeat) := io.core.resp.bits.data }
        } else {
          when (isLd) { ldBufV(0) := (io.core.resp.bits.data >> (subOff << 3))(vLen - 1, 0) }
        }
        rspBeat := rspBeat + 1.U
        when (rspBeat === (nBeats - 1).U) {
          when (noData) { complete(0.U) }                     // no element: retires here, no VPU
            .elsewhen (isLd) { state := sVpu }
            .otherwise { io.ovi.stDone := true.B; state := sIdle }   // spm_st completes via the VPU
        }
      }
    }
    // ---- hand the checked spm_ld / spm_st to the VPU
    is (sVpu) {
      when (io.vpuReq.fire) {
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
        when (pk.last) { startSlot() }
      }
    }
    // ---- bridges: regular side (after every SPM-side check)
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
          // PMP / permission failure, or operand memory not PMA-cacheable main memory (MMIO, non-cacheable,
          // unmapped): access fault before any side effect. The 64 B granule is naturally aligned and never
          // straddles a PMA region, so the first faulting byte is reg_addr.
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
          // tval = first byte of the failing beat (reg_addr + its offset in the span)
          raise(Causes.load_access.U, va + (io.core.resp.bits.errAddr - pa), None)
        } .otherwise { state := sCpC }
      }
    }
    is (sCpC) {
      io.core.req.valid := true.B
      io.core.req.bits.kind := SpmKind.CP_COMMIT
      io.core.req.bits.mask := ~0.U(slotBytes.W)
      when (io.core.req.fire) { state := sCpCW }
    }
    is (sCpCW) {
      io.core.resp.ready := true.B
      when (io.core.resp.fire) {
        assert(io.core.resp.bits.status === SpmStatus.OK, "CacheFlex SPM unit: CP_COMMIT failed after passing checks")
        complete(0.U)
      }
    }
    // ---- spm_wb: coherent write of one slot. A destination bus error after the precise checks has no
    // architectural report in ISA_ABI v2 (no WB bus-error flag / counter): the op retires.
    is (sWb) {
      io.core.req.valid := true.B
      io.core.req.bits.kind := SpmKind.WB
      io.core.req.bits.pa   := pa
      when (io.core.req.fire) { state := sWbW }
    }
    is (sWbW) {
      io.core.resp.ready := true.B
      when (io.core.resp.fire) { complete(0.U) }
    }
    // ---- spm_deallocate PRESERVE: spill target validity before any effect.
    // DL_CHK streams the logical offset of each live slot owned by spm_ctl.OWNER_ID (req.owner) in the
    // returned ways (pre-dealloc WAY_MAP), then a terminator. Each target [backing + off, +64) must not
    // wrap past 2^64, must lie below 2^paddrBits (the L2 spill address width; never truncated), must be
    // PMA-cacheable main memory (TLB passthrough lookup) and must pass PMP write permission for
    // status.prv (dlPmp). The whole stream is drained before deciding; with no live owned slot nothing
    // is checked (backing == 0 / misaligned was rejected in sDec).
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
          when (dlBad) { spmFaultRaise(P.SPM_FAULT_BACKING_INVALID.U, st.backing) }   // zero effect
            .otherwise { state := sDl }
        } .elsewhen (!dlBad) {
          // targets are 64 B aligned (64 B-aligned backing + slot offset), so tgt < 2^paddrBits
          // implies the whole target is below 2^paddrBits
          when ((tgt >> math.min(c.paddrBits, paddrBits)) =/= 0.U) { dlBad := true.B }
            .otherwise { dlTgt := tgt(c.paddrBits - 1, 0); state := sDlTlb }
        }
      }
    }
    is (sDlTlb) {
      io.core.tlbReq.valid := true.B
      when (io.core.tlbReq.fire && !io.core.tlbResp.miss) {   // passthrough never misses
        // BACKING_INVALID unless every target is PMP-writable, PMA-cacheable and PMA-writable main memory
        // (ISA_ABI section 2, deallocation). tlbResp.ae.st is the TLB's store access-exception term for this
        // address (PMA write permission and PMP), independent of the request command.
        when (!io.core.tlbResp.cacheable || io.core.tlbResp.ae.st || !dlPmp.io.w) { dlBad := true.B }
        state := sDlChkW
      }
    }
    // ---- spm_deallocate: drain (no retained bridge records in Stage A), spill / wipe, return the ways
    is (sDl) {
      io.core.req.valid := true.B
      io.core.req.bits.kind     := SpmKind.DEALLOC
      io.core.req.bits.wayMask  := dlBm(c.nWays - 1, 0)
      io.core.req.bits.preserve := dlPreserve
      // every spill target was proved < 2^paddrBits by the DL_CHK pass, so this truncation never changes
      // a target; owner (default above) = spm_ctl.OWNER_ID scopes the spill
      io.core.req.bits.pa       := st.backing(c.paddrBits - 1, 0)
      io.core.req.bits.wayMap   := wm
      when (io.core.req.fire) { state := sDlW }
    }
    is (sDlW) {
      io.core.resp.ready := true.B
      when (io.core.resp.fire) {
        io.core.setWayMap.valid := true.B
        io.core.setWayMap.bits  := dlNewMap
        complete(dlNewMap)   // rd = new WAY_MAP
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

/** CacheFlex: SPM unit hookup in BoomCore (CF profiles only; called from core.scala). L2 sideband, SPM CSR
  * block update ports, the bridge TLB (own entries on the spare PTW port io.ptw_tlb, sfence like the
  * frontend), retired-instruction / conversion / dealloc-spill counter events, and the full XLEN tval of
  * spm_fault (rob badvaddr is coreMaxAddrBits wide; the CF CSRFile keeps XLEN-wide mtval/stval). */
object SpmCoreHookup {
  def apply(core: BoomCore, edge: freechips.rocketchip.tilelink.TLEdgeOut)(implicit p: Parameters): Unit = {
    val sio = core.exe_units.vec_exe_unit.io.ovi.spm.get
    val l2  = core.io.spm.get
    val cf  = core.spm_csrs.get.io.cf.get
    val ev  = core.spm_csrs.get.io.events

    l2.req <> sio.req
    sio.resp <> l2.resp
    l2.wayMap := cf.state.wayMap
    sio.csr := cf.state
    sio.status := core.csr.io.status
    sio.pmp := core.csr.io.pmp   // spill-target PMP check
    sio.vmEnabled := core.csr.io.ptbr.mode =/= 0.U && core.csr.io.status.dprv <= PRV.S.U
    cf.setFault  := sio.setFault
    cf.setWayMap := sio.setWayMap
    cf.cfgWrite  := sio.cfgWrite
    cf.pendingBridges := sio.pendingBridges

    val spm_tlb = Module(new freechips.rocketchip.rocket.TLB(false, SpmUnit.lgMaxSize,
      freechips.rocketchip.rocket.TLBConfig(nSets = 1, nWays = 4))(edge, p))
    spm_tlb.io.req <> sio.tlbReq
    sio.tlbResp := spm_tlb.io.resp
    spm_tlb.io.sfence := core.io.ifu.sfence
    spm_tlb.io.kill := false.B
    core.io.ptw_tlb <> spm_tlb.io.ptw

    // counters: retired (committed) instructions only; a faulting or squashed op never commits
    def committed(pat: BitPat): Bool = (0 until core.coreWidth).map(w => core.rob.io.commit.arch_valids(w) &&
      pat === core.rob.io.commit.uops(w).inst).reduce(_||_)
    ev.ld := committed(SpmPats.LD)
    ev.st := committed(SpmPats.ST)
    ev.cp := committed(SpmPats.CP)
    ev.wb := committed(SpmPats.WB)
    ev.convClean := l2.convClean
    ev.convDirty := l2.convDirty
    ev.spill     := l2.spill

    // (TASK-22) A 7-way PRESERVE spm_deallocate sits at the ROB head for ~10^5 cycles (DL_CHK + DEALLOC
    // sweeps of all 1024 sets, one coherent spill Put per live slot), far beyond BoomCore's sim-only
    // 2^hangBit no-commit watchdog. While its sweep is pending, every set the L2 completes
    // (SpmL2Port.progress) counts as forward progress and restarts the idle count. Likewise every L2
    // sideband response to an in-flight CacheFlex op (spm_cp fetch/commit, spm_wb, multi-beat spm_ld /
    // spm_st, DL_CHK stream beats) is forward progress. A stalled op sends nothing, so the watchdog still
    // fires 2^hangBit cycles after the last progress. CF only (this hookup is not elaborated otherwise).
    when ((l2.progress && sio.dlPending) || (l2.resp.fire && sio.busy)) { core.idle_cycles := 0.U }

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
    // full XLEN {subcode, operand} only for spm_fault; the SPM unit's regular-side faults (bridge page /
    // access) use the same folded encoding as every other trap
    when (core.tval_valid && spm_tval_v) {
      core.csr.io.tval := Mux(core.csr.io.cause === P.SPM_FAULT_CAUSE.U, spm_tval,
        Sext(core.encodeVirtualAddress(spm_tval, spm_tval), core.xLen))
    }
  }
}

/** CacheFlex: spm_ld / spm_st data path inside OviWrapper (CF profiles only; called from
  * ovi_wrapper/ovi.scala). A checked spm_ld / spm_st (SpmUnit) is presented to the VPU as the unit-stride
  * vle<SEW>.v / vse<SEW>.v with the same vd/vs3 and vm (EEW = vtype.vsew, LMUL = 1 guaranteed by the SPM
  * unit; vl / vstart / vm are honoured by the VPU), so the VPU, the vLSIQ and the load/store generators
  * run unchanged with base = spm_off (vlenb-aligned, so packet addresses index the vlenb buffer directly). While that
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

    // ---- instruction rewrite (standard RVV unit-stride encoding; vm bit position from the registry)
    val req_inst   = w.io.req.bits.uop.inst
    val req_is_spm = SpmDecode.isVecOp(req_inst)
    val req_is_st  = SpmPats.ST === req_inst
    val vsew       = w.io.vconfig.vtype.vsew
    val rvv_width  = Mux(vsew === 0.U, 0.U(3.W), Cat(1.U(1.W), vsew(1, 0)))   // e8 000, e16 101, e32 110, e64 111
    val spm_inst   = Cat(
      0.U(3.W),                                                                   // nf
      0.U(1.W),                                                                   // mew
      0.U(2.W),                                                                   // mop: unit stride
      req_inst(P.INSN_VM_BIT),                                                    // vm
      0.U(5.W),                                                                   // lumop / sumop
      SpmUnit.rs1Field(req_inst),                                                 // rs1 = spm_off
      rvv_width,
      SpmUnit.rdField(req_inst),                                                  // vd / vs3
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
      // same truncation as the LSU echo (reqHelp.Mask): a packet covers at most dmemW/8 elements, so 32
      // mask bits suffice at every VLEN
      vpu.io.load_mask       := ld_pkt.bits.mask_data(31, 0)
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
