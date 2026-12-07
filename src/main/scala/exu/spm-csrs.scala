//******************************************************************************
// CacheFlex (TASK-8, Phase 2 Stage A): privileged SPM CSR block (ISA_ABI_SPEC.md section 4).
//------------------------------------------------------------------------------
// Two independently-enabled parts, both exposed to software through the CSRFile ExtCSR hook
// (rocket tile/CustomCSRs.scala, rocket/CSR.scala):
//   * SPM event-counter block (p(SpmCountersKey), every named profile, BL and CF): the 7 registry
//     counters spm_cnt_* (CacheFlexConsts.SPM_COUNTERS), 64-bit, reset 0, read-only. In BL every
//     event input is tied false, so they read 0 (the measured BL value).
//   * CF block (p(CacheFlexKey).isDefined, U50CacheFlex* only): spm_ctl, spm_base, spm_bound,
//     spm_backing_ptr (S RW) and spm_status (S RO). Absent in BL: access raises illegal-instruction
//     (CSR does not exist), matching the spike `cacheflex_bl` model.
// Every address, field position/width, access mode, privilege, version, fault code and the L2
// way rule comes from cacheflex.contracts.CacheFlexConsts (contracts/generated); nothing is
// restated here.
//
// Hook points for the SPM unit (tied off by SpmCsrs.attach, called from exu/core.scala as
// `val spm_csrs = SpmCsrs.attach(csr.io.extCSRs)`; drive them with connections after that line):
//   io.events              Input  SpmEvents: one-cycle pulses
//     .ld/.st/.cp/.wb       a retired (committed, non-faulting) spm_ld/spm_st/spm_cp/spm_wb
//     .convClean/.convDirty first-touch conversion performed (SpmL2Port.convClean/convDirty)
//     .wbBusErr             post-commit spm_wb destination bus error: increments spm_cnt_wb_bus_err
//                           and (CF) sets the sticky spm_ctl.WB_BUS_ERR flag (one source of truth)
//   io.cf.get (CF only):
//     .cfgWrite             Flipped(Valid(SpmCfgWrite{sel, data})): spm_config, applied with exactly
//                           the csrw logic of the CSR selected by SPM_CONFIG_SEL_* (incl. WAY_MAP
//                           WARL set-only); the unit must raise illegal-instruction for unknown selectors
//                           itself and never assert this then
//     .setFault             Flipped(Valid(UInt(SPM_CTL_FAULT_WIDTH))): latch spm_ctl.FAULT (spm_fault)
//     .setWayMap            Flipped(Valid(UInt(nWays))): spm_allocate/spm_deallocate WAY_MAP update
//                           (legality is checked by the unit: L2_WAY_BITMAP_TRAP_FAULT)
//     .pendingBridges       Input(UInt(PENDING_BRIDGES_WIDTH)): saturating count for spm_status
//     .state                Output SpmCsrState: current en/policy/wbBusErr/fault/wayMap/owner and
//                           base/bound/backing as full byte values (low bits zero)
// Same-cycle priority: CSR instruction write / cfgWrite first, then the hardware set ports
// (setFault, setWayMap, events.wbBusErr) win, so a sticky error is never lost.
//******************************************************************************

package boom.exu

import chisel3._
import chisel3.util._

import org.chipsalliance.cde.config.Parameters
import freechips.rocketchip.tile.{ExtCSR, ExtCSRIO}
import freechips.rocketchip.rocket.CSR
import freechips.rocketchip.cacheflex.{CacheFlexKey, CacheFlexParams, SpmCountersKey}
import cacheflex.contracts.{CacheFlexConsts => C}

import boom.common._

/** One-cycle SPM event pulses (counter increments; wbBusErr also sets spm_ctl.WB_BUS_ERR in CF). */
class SpmEvents extends Bundle {
  val ld        = Bool()
  val st        = Bool()
  val cp        = Bool()
  val wb        = Bool()
  val convClean = Bool()
  val convDirty = Bool()
  val wbBusErr  = Bool()
}

/** spm_config write: architecturally identical to csrw of the CSR selected by sel. */
class SpmCfgWrite extends Bundle {
  val sel  = UInt(SpmCsrs.cfgSelBits.W)
  val data = UInt(C.XLEN.W)
}

/** Current CF SPM state for the SPM unit / L2 sideband. */
class SpmCsrState(val c: CacheFlexParams) extends Bundle {
  val en       = Bool()
  val policy   = Bool()
  val wbBusErr = Bool()
  val fault    = UInt(C.SPM_CTL_FAULT_WIDTH.W)
  val wayMap   = UInt(c.nWays.W)
  val owner    = UInt(C.SPM_CTL_OWNER_ID_WIDTH.W)
  val base     = UInt(C.XLEN.W)   // spm_base   (byte offset, bits below SPM_BASE_BASE_LSB are 0)
  val bound    = UInt(C.XLEN.W)   // spm_bound  (byte offset, bits below SPM_BOUND_BOUND_LSB are 0)
  val backing  = UInt(C.XLEN.W)   // spm_backing_ptr (bits below SPM_BACKING_PTR_ADDR_LSB are 0)
}

class SpmCsrsCfIO(val c: CacheFlexParams) extends Bundle {
  val cfgWrite       = Flipped(Valid(new SpmCfgWrite))
  val setFault       = Flipped(Valid(UInt(C.SPM_CTL_FAULT_WIDTH.W)))
  val setWayMap      = Flipped(Valid(UInt(c.nWays.W)))
  val pendingBridges = Input(UInt(C.SPM_STATUS_PENDING_BRIDGES_WIDTH.W))
  val state          = Output(new SpmCsrState(c))
}

object SpmCsrs {
  private def ro(access: Int): Boolean = access == C.ACCESS_RO

  /** (address, access, privilege) of the CF CSRs, in registry order. */
  val cfCsrs: Seq[(Int, Int, Int)] = Seq(
    (C.CSR_SPM_CTL,         C.SPM_CTL_ACCESS,         C.SPM_CTL_PRIV),
    (C.CSR_SPM_BASE,        C.SPM_BASE_ACCESS,        C.SPM_BASE_PRIV),
    (C.CSR_SPM_BOUND,       C.SPM_BOUND_ACCESS,       C.SPM_BOUND_PRIV),
    (C.CSR_SPM_BACKING_PTR, C.SPM_BACKING_PTR_ACCESS, C.SPM_BACKING_PTR_PRIV),
    (C.CSR_SPM_STATUS,      C.SPM_STATUS_ACCESS,      C.SPM_STATUS_PRIV))

  /** (address, access, privilege) of the counter CSRs, in address order. */
  val counterCsrs: Seq[(Int, Int, Int)] = {
    val acc = Map(
      C.CSR_SPM_CNT_LD -> (C.SPM_CNT_LD_ACCESS, C.SPM_CNT_LD_PRIV),
      C.CSR_SPM_CNT_ST -> (C.SPM_CNT_ST_ACCESS, C.SPM_CNT_ST_PRIV),
      C.CSR_SPM_CNT_CP -> (C.SPM_CNT_CP_ACCESS, C.SPM_CNT_CP_PRIV),
      C.CSR_SPM_CNT_WB -> (C.SPM_CNT_WB_ACCESS, C.SPM_CNT_WB_PRIV),
      C.CSR_SPM_CNT_CONV_CLEAN -> (C.SPM_CNT_CONV_CLEAN_ACCESS, C.SPM_CNT_CONV_CLEAN_PRIV),
      C.CSR_SPM_CNT_CONV_DIRTY -> (C.SPM_CNT_CONV_DIRTY_ACCESS, C.SPM_CNT_CONV_DIRTY_PRIV),
      C.CSR_SPM_CNT_WB_BUS_ERR -> (C.SPM_CNT_WB_BUS_ERR_ACCESS, C.SPM_CNT_WB_BUS_ERR_PRIV))
    require(C.SPM_COUNTERS.size == C.SPM_COUNTER_COUNT && C.SPM_COUNTERS.forall(e => acc.contains(e._1)))
    C.SPM_COUNTERS.map { case (a, _, _) => (a, acc(a)._1, acc(a)._2) }
  }

  /** spm_config selector -> target CSR (SPM_CONFIG_SEL_*). */
  val cfgSel: Seq[(Int, Int)] = Seq(
    C.SPM_CONFIG_SEL_SPM_CTL         -> C.CSR_SPM_CTL,
    C.SPM_CONFIG_SEL_SPM_BASE        -> C.CSR_SPM_BASE,
    C.SPM_CONFIG_SEL_SPM_BOUND       -> C.CSR_SPM_BOUND,
    C.SPM_CONFIG_SEL_SPM_BACKING_PTR -> C.CSR_SPM_BACKING_PTR)
  val cfgSelBits: Int = log2Ceil(cfgSel.map(_._1).max + 1)

  private def toExt(s: Seq[(Int, Int, Int)]): Seq[ExtCSR] = s.map { case (a, acc, priv) =>
    // The CSRFile enforces privilege from the address encoding: it must equal the registry privilege.
    require(CSR.mode(a) == priv, f"CSR 0x$a%x: address-encoded privilege ${CSR.mode(a)} != registry $priv")
    ExtCSR(a, ro(acc))
  }

  /** ExtCSRs the CSRFile must decode; Nil (nothing elaborated) when neither key is set. */
  def decls(counters: Boolean, cf: Boolean): Seq[ExtCSR] =
    (if (cf) toExt(cfCsrs) else Nil) ++ (if (counters) toExt(counterCsrs) else Nil)
  def declsFor(implicit p: Parameters): Seq[ExtCSR] = decls(p(SpmCountersKey), p(CacheFlexKey).isDefined)

  /** Extra exception causes with a valid tval (core.scala tval_valid): spm_fault in CF profiles. */
  def tvalCauses(implicit p: Parameters): Seq[UInt] =
    if (p(CacheFlexKey).isDefined) Seq(C.CAUSE_SPM_FAULT.U) else Nil

  /** Instantiate the block in the calling (core) module and connect it to the CSRFile ExtCSR ports
    * (`csr.io.extCSRs`). All SPM-unit hook inputs are tied off here (BL: no SPM event can occur);
    * the SPM unit overrides them with later connections. None when no ExtCSRs are configured. */
  def attach(ext: Option[Vec[ExtCSRIO]])(implicit p: Parameters): Option[SpmCsrs] = {
    val d = declsFor(p)
    require(ext.isDefined == d.nonEmpty && ext.forall(_.size == d.size))
    ext.map { e =>
      val m = Module(new SpmCsrs(d))
      m.suggestName("spm_csrs")
      m.io.csr <> e
      m.io.events := 0.U.asTypeOf(new SpmEvents)
      m.io.cf.foreach { cf =>
        cf.cfgWrite.valid  := false.B
        cf.cfgWrite.bits   := DontCare
        cf.setFault.valid  := false.B
        cf.setFault.bits   := DontCare
        cf.setWayMap.valid := false.B
        cf.setWayMap.bits  := DontCare
        cf.pendingBridges  := 0.U
      }
      m
    }
  }
}

class SpmCsrs(val decls: Seq[ExtCSR])(implicit p: Parameters) extends BoomModule
{
  val cfParams = p(CacheFlexKey)
  val hasCounters = p(SpmCountersKey)
  require(decls == SpmCsrs.declsFor(p), "SpmCsrs: decls must come from SpmCsrs.declsFor(p)")
  require(decls.nonEmpty)
  require(xLen == C.XLEN)

  val io = IO(new Bundle {
    val csr    = Flipped(Vec(decls.size, new ExtCSRIO))
    val events = Input(new SpmEvents)
    val cf     = cfParams.map(c => new SpmCsrsCfIO(c))
  })

  private def idx(addr: Int): Int = decls.indexWhere(_.id == addr)
  private def fld(v: UInt, lsb: Int, w: Int): UInt = v(lsb + w - 1, lsb)
  private def place(v: UInt, lsb: Int, w: Int): UInt = (v.pad(w)(w - 1, 0) << lsb).pad(C.XLEN)(C.XLEN - 1, 0) // CacheFlex (TASK-8, core worker): pad before slicing (narrow fields failed CF elaboration)

  io.csr.foreach(_.rdata := 0.U)

  //----------------------------------------------------------------------------
  // SPM event counters (csrs.spm_counters): monotonic, reset SPM_COUNTER_RESET_VALUE, read-only.
  if (hasCounters) {
    require(C.SPM_COUNTER_WIDTH_BITS <= C.XLEN && C.SPM_COUNTER_READ_ONLY)
    val ev = Map(
      C.CSR_SPM_CNT_LD         -> io.events.ld,
      C.CSR_SPM_CNT_ST         -> io.events.st,
      C.CSR_SPM_CNT_CP         -> io.events.cp,
      C.CSR_SPM_CNT_WB         -> io.events.wb,
      C.CSR_SPM_CNT_CONV_CLEAN -> io.events.convClean,
      C.CSR_SPM_CNT_CONV_DIRTY -> io.events.convDirty,
      C.CSR_SPM_CNT_WB_BUS_ERR -> io.events.wbBusErr)
    for ((a, _, _) <- SpmCsrs.counterCsrs) {
      val cnt = RegInit(C.SPM_COUNTER_RESET_VALUE.U(C.SPM_COUNTER_WIDTH_BITS.W))
      when (ev(a)) { cnt := cnt + 1.U }
      io.csr(idx(a)).rdata := cnt
    }
  }

  //----------------------------------------------------------------------------
  // CF block
  cfParams.foreach { c =>
    val cf = io.cf.get
    val nWays = c.nWays
    val maxWays = C.maxSpmWays(nWays)
    require(nWays <= C.SPM_CTL_WAY_MAP_WIDTH && nWays <= C.SPM_STATUS_ACTIVE_WAYS_WIDTH && nWays < (1 << C.SPM_STATUS_L2_WAYS_WIDTH))
    require(maxWays >= 0 && maxWays < (1 << C.SPM_STATUS_MAX_SPM_WAYS_WIDTH))
    require(vLen / 8 < (1 << C.SPM_STATUS_VLENB_WIDTH))
    val isaMajor = C.SPM_ISA_VERSION >>> 16
    val isaMinor = C.SPM_ISA_VERSION & 0xFFFF
    require(isaMajor < (1 << C.SPM_STATUS_ISA_MAJOR_WIDTH) && isaMinor < (1 << C.SPM_STATUS_ISA_MINOR_WIDTH))

    val en       = RegInit(false.B)
    val policy   = RegInit(false.B)
    val wbBusErr = RegInit(false.B)
    val fault    = RegInit(C.SPM_FAULT_NONE.U(C.SPM_CTL_FAULT_WIDTH.W))
    val wayMap   = RegInit(0.U(nWays.W))
    val owner    = RegInit(0.U(C.SPM_CTL_OWNER_ID_WIDTH.W))
    val base     = RegInit(0.U(C.SPM_BASE_BASE_WIDTH.W))
    val bound    = RegInit(0.U(C.SPM_BOUND_BOUND_WIDTH.W))
    val backing  = RegInit(0.U(C.SPM_BACKING_PTR_ADDR_WIDTH.W))

    val ctl_rd = place(en, C.SPM_CTL_EN_LSB, C.SPM_CTL_EN_WIDTH) |
                 place(policy, C.SPM_CTL_POLICY_LSB, C.SPM_CTL_POLICY_WIDTH) |
                 place(wbBusErr, C.SPM_CTL_WB_BUS_ERR_LSB, C.SPM_CTL_WB_BUS_ERR_WIDTH) |
                 place(fault, C.SPM_CTL_FAULT_LSB, C.SPM_CTL_FAULT_WIDTH) |
                 place(wayMap, C.SPM_CTL_WAY_MAP_LSB, C.SPM_CTL_WAY_MAP_WIDTH) |
                 place(owner, C.SPM_CTL_OWNER_ID_LSB, C.SPM_CTL_OWNER_ID_WIDTH)
    val base_rd    = place(base, C.SPM_BASE_BASE_LSB, C.SPM_BASE_BASE_WIDTH)
    val bound_rd   = place(bound, C.SPM_BOUND_BOUND_LSB, C.SPM_BOUND_BOUND_WIDTH)
    val backing_rd = place(backing, C.SPM_BACKING_PTR_ADDR_LSB, C.SPM_BACKING_PTR_ADDR_WIDTH)
    val status_rd =
      place((vLen / 8).U, C.SPM_STATUS_VLENB_LSB, C.SPM_STATUS_VLENB_WIDTH) |
      place(wbBusErr, C.SPM_STATUS_WB_BUS_ERR_LSB, C.SPM_STATUS_WB_BUS_ERR_WIDTH) |
      place(maxWays.U, C.SPM_STATUS_MAX_SPM_WAYS_LSB, C.SPM_STATUS_MAX_SPM_WAYS_WIDTH) |
      place(nWays.U, C.SPM_STATUS_L2_WAYS_LSB, C.SPM_STATUS_L2_WAYS_WIDTH) |
      place(wayMap, C.SPM_STATUS_ACTIVE_WAYS_LSB, C.SPM_STATUS_ACTIVE_WAYS_WIDTH) |
      place(cf.pendingBridges, C.SPM_STATUS_PENDING_BRIDGES_LSB, C.SPM_STATUS_PENDING_BRIDGES_WIDTH) |
      place(isaMinor.U, C.SPM_STATUS_ISA_MINOR_LSB, C.SPM_STATUS_ISA_MINOR_WIDTH) |
      place(isaMajor.U, C.SPM_STATUS_ISA_MAJOR_LSB, C.SPM_STATUS_ISA_MAJOR_WIDTH)

    io.csr(idx(C.CSR_SPM_CTL)).rdata         := ctl_rd
    io.csr(idx(C.CSR_SPM_BASE)).rdata        := base_rd
    io.csr(idx(C.CSR_SPM_BOUND)).rdata       := bound_rd
    io.csr(idx(C.CSR_SPM_BACKING_PTR)).rdata := backing_rd
    io.csr(idx(C.CSR_SPM_STATUS)).rdata      := status_rd

    // csrw (CSR instruction) or spm_config to a RW CF CSR: same write logic.
    def wr(addr: Int): (Bool, UInt) = {
      val sel = SpmCsrs.cfgSel.find(_._2 == addr).get._1
      val viaCfg = cf.cfgWrite.valid && cf.cfgWrite.bits.sel === sel.U
      val e = io.csr(idx(addr))
      (e.wen || viaCfg, Mux(viaCfg, cf.cfgWrite.bits.data, e.wdata))
    }
    // Software-writable iff the registry field access is RW (spike uses the same rule).
    def rw(access: Int): Boolean = access == C.ACCESS_RW

    val (ctl_wen, ctl_wd) = wr(C.CSR_SPM_CTL)
    when (ctl_wen) {
      if (rw(C.SPM_CTL_EN_ACCESS))         { en       := fld(ctl_wd, C.SPM_CTL_EN_LSB, C.SPM_CTL_EN_WIDTH) }
      if (rw(C.SPM_CTL_POLICY_ACCESS))     { policy   := fld(ctl_wd, C.SPM_CTL_POLICY_LSB, C.SPM_CTL_POLICY_WIDTH) }
      if (rw(C.SPM_CTL_WB_BUS_ERR_ACCESS)) { wbBusErr := fld(ctl_wd, C.SPM_CTL_WB_BUS_ERR_LSB, C.SPM_CTL_WB_BUS_ERR_WIDTH) }
      if (rw(C.SPM_CTL_FAULT_ACCESS))      { fault    := fld(ctl_wd, C.SPM_CTL_FAULT_LSB, C.SPM_CTL_FAULT_WIDTH) }
      if (rw(C.SPM_CTL_OWNER_ID_ACCESS))   { owner    := fld(ctl_wd, C.SPM_CTL_OWNER_ID_LSB, C.SPM_CTL_OWNER_ID_WIDTH) }
      if (rw(C.SPM_CTL_WAY_MAP_ACCESS)) {
        // CacheFlex (TASK-8, registry 1.6.0): csrs.spm_ctl.WAY_MAP is WARL SET-ONLY
        // (CacheFlexConsts.wayMapDirectWrite, ISA_ABI §2 "WAY_MAP updates"): only new = w & ~WAY_MAP counts;
        // new == 0 -> unchanged; else new is checked exactly like an spm_allocate bitmap (no bit >= nWays,
        // popcount(WAY_MAP | new) in [L2_MIN_SPM_WAYS, maxSpmWays]) and WAY_MAP |= new on pass, unchanged
        // on fail. Bits that would clear are ignored; never a trap or FAULT code (csrw and spm_config alike).
        // Ways leave SPM mode only through spm_deallocate.
        require(C.SPM_CTL_WAY_MAP_WRITE_RULE == "WARL_SET_ONLY", "CacheFlex: unknown spm_ctl.WAY_MAP write rule")
        val wm = fld(ctl_wd, C.SPM_CTL_WAY_MAP_LSB, C.SPM_CTL_WAY_MAP_WIDTH)
        val newBits = wm & ~wayMap.pad(C.SPM_CTL_WAY_MAP_WIDTH)
        val inRange = if (nWays < C.SPM_CTL_WAY_MAP_WIDTH) newBits(C.SPM_CTL_WAY_MAP_WIDTH - 1, nWays) === 0.U else true.B
        val total = PopCount(wayMap | newBits(nWays - 1, 0))
        when (newBits =/= 0.U && inRange && total >= C.L2_MIN_SPM_WAYS.U && total <= maxWays.U) {
          wayMap := wayMap | newBits(nWays - 1, 0)
        }
      }
    }
    val (base_wen, base_wd) = wr(C.CSR_SPM_BASE)
    if (rw(C.SPM_BASE_BASE_ACCESS)) {
      when (base_wen) { base := fld(base_wd, C.SPM_BASE_BASE_LSB, C.SPM_BASE_BASE_WIDTH) }
    }
    val (bound_wen, bound_wd) = wr(C.CSR_SPM_BOUND)
    if (rw(C.SPM_BOUND_BOUND_ACCESS)) {
      when (bound_wen) { bound := fld(bound_wd, C.SPM_BOUND_BOUND_LSB, C.SPM_BOUND_BOUND_WIDTH) }
    }
    val (backing_wen, backing_wd) = wr(C.CSR_SPM_BACKING_PTR)
    if (rw(C.SPM_BACKING_PTR_ADDR_ACCESS)) {
      when (backing_wen) { backing := fld(backing_wd, C.SPM_BACKING_PTR_ADDR_LSB, C.SPM_BACKING_PTR_ADDR_WIDTH) }
    }
    assert(!(cf.cfgWrite.valid && io.csr.map(_.wen).reduce(_||_)),
      "SpmCsrs: spm_config write and CSR instruction write in the same cycle")

    // Hardware update ports (after the software writes: hardware wins on a same-cycle collision).
    when (cf.setFault.valid) { fault := cf.setFault.bits }
    when (cf.setWayMap.valid) { wayMap := cf.setWayMap.bits }
    when (io.events.wbBusErr) { wbBusErr := true.B }  // sticky; never cleared by hardware

    cf.state.en       := en
    cf.state.policy   := policy
    cf.state.wbBusErr := wbBusErr
    cf.state.fault    := fault
    cf.state.wayMap   := wayMap
    cf.state.owner    := owner
    cf.state.base     := base_rd
    cf.state.bound    := bound_rd
    cf.state.backing  := backing_rd
  }
}
