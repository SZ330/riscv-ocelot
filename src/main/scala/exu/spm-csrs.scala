//******************************************************************************
// CacheFlex: privileged SPM CSR block (specs/ISA_ABI_SPEC.md §3, contracts/interface_registry.json
// `csrs`, `spm_ctl_fields`, `spm_status_fields`, `spm_config_selectors`).
//------------------------------------------------------------------------------
// Two parts, both exposed to software through the CSRFile ExtCSR hook (rocket tile/CustomCSRs.scala,
// rocket/CSR.scala):
//   * SPM event-counter block (p(SpmCountersKey)): the 7 registry counters spm_cnt_* (0x5C5..0x5CB),
//     64-bit, reset 0, read-only.
//   * CF block (p(CacheFlexKey).isDefined): spm_ctl, spm_base, spm_bound, spm_backing_ptr (S RW) and
//     spm_status (S RO).
// The CSRFile enforces the privilege from the address encoding (0x5Cx = S-mode, R/W space: U-mode access
// is illegal-instruction) and raises illegal-instruction for any write (incl. csrrw x0) to a read-only
// ExtCSR (rocket/CSR.scala write_illegal hook). Every address, field position/width, selector and the
// ISA version come from the generated object cacheflex.CacheFlexParams (hw/generated); nothing is
// restated here.
//
// Hook points for the SPM unit (tied off by SpmCsrs.attach, called from exu/core.scala as
// `val spm_csrs = SpmCsrs.attach(csr.io.extCSRs)`; driven by SpmCoreHookup after that line):
//   io.events              Input SpmEvents: one-cycle pulses
//     .ld/.st/.cp/.wb       a committed (non-faulting) spm_ld/spm_st/spm_cp/spm_wb
//     .convClean/.convDirty first-touch conversion performed (SpmL2Port.convClean/convDirty)
//     .spill                live owned X slot spilled by spm_deallocate(preserve) (SpmL2Port.spill)
//   io.cf.get (CF only):
//     .cfgWrite             spm_config: applied with exactly the csrw logic of the selected CSR
//     .setFault             spm_fault subcode: sets spm_ctl.FAULT_FLAGS bit (subcode - 1)
//     .setWayMap            spm_allocate/spm_deallocate WAY_MAP update (legality checked by the unit)
//     .pendingBridges       in-flight spm_cp/spm_wb count for spm_status.PENDING_BRIDGE
//     .state                current enable/WAY_MAP/OWNER_ID and full 64-bit base/bound/backing_ptr
// Same-cycle priority: CSR instruction write / cfgWrite first, then the hardware set ports win
// (a FAULT_FLAGS hardware set is never lost to a software clear).
//******************************************************************************

package boom.exu

import chisel3._
import chisel3.util._

import org.chipsalliance.cde.config.Parameters
import freechips.rocketchip.tile.{ExtCSR, ExtCSRIO}
import freechips.rocketchip.rocket.{CSR, PRV}
import freechips.rocketchip.cacheflex.{CacheFlexKey, CacheFlexHwParams, SpmCountersKey}
import _root_.cacheflex.{CacheFlexParams => P}

import boom.common._

/** One-cycle SPM event pulses (counter increments). */
class SpmEvents extends Bundle {
  val ld        = Bool()
  val st        = Bool()
  val cp        = Bool()
  val wb        = Bool()
  val convClean = Bool()
  val convDirty = Bool()
  val spill     = Bool()
}

/** spm_config write: architecturally identical to a CSR write of the register selected by sel. */
class SpmCfgWrite extends Bundle {
  val sel  = UInt(SpmCsrs.cfgSelBits.W)
  val data = UInt(SpmCsrs.XLEN.W)
}

/** Current CF SPM state for the SPM unit / L2 sideband. */
class SpmCsrState(val c: CacheFlexHwParams) extends Bundle {
  val en       = Bool()
  val wayMap   = UInt(c.nWays.W)
  val owner    = UInt(P.SPM_CTL_OWNER_ID_WIDTH.W)
  val base     = UInt(SpmCsrs.XLEN.W)   // spm_base (full 64-bit logical byte offset)
  val bound    = UInt(SpmCsrs.XLEN.W)   // spm_bound (exclusive)
  val backing  = UInt(SpmCsrs.XLEN.W)   // spm_backing_ptr (full 64-bit physical address)
}

class SpmCsrsCfIO(val c: CacheFlexHwParams) extends Bundle {
  val cfgWrite       = Flipped(Valid(new SpmCfgWrite))
  val setFault       = Flipped(Valid(UInt(P.TVAL_SUBCODE_WIDTH.W)))   // spm_fault subcode
  val setWayMap      = Flipped(Valid(UInt(c.nWays.W)))
  val pendingBridges = Input(UInt(P.SPM_STATUS_PENDING_BRIDGE_WIDTH.W))
  val state          = Output(new SpmCsrState(c))
}

object SpmCsrs {
  val XLEN = 64

  /** spm_fault subcodes with an assigned FAULT_FLAGS bit (subcode - 1). */
  val faultSubcodes: Seq[Int] = Seq(P.SPM_FAULT_BAD_BITMAP, P.SPM_FAULT_OUT_OF_BOUNDS, P.SPM_FAULT_MISALIGNED,
    P.SPM_FAULT_BACKING_INVALID, P.SPM_FAULT_NOT_ENABLED)
  val faultFlagsMask: BigInt = faultSubcodes.map(s => BigInt(1) << (s - 1)).reduce(_ | _)

  /** (address, readOnly) of the CF CSRs (spm_ctl .. spm_status), in address order. */
  val cfCsrs: Seq[(Int, Boolean)] =
    Seq(P.CSR_SPM_CTL, P.CSR_SPM_BASE, P.CSR_SPM_BOUND, P.CSR_SPM_BACKING_PTR, P.CSR_SPM_STATUS)
      .map(a => (a, P.csrReadOnly.contains(a)))

  /** (address, readOnly) of the counter CSRs, in registry order. */
  val counterCsrs: Seq[(Int, Boolean)] = {
    require(P.counterCsrs.size == P.NUM_COUNTERS && P.counterCsrs.forall(P.csrReadOnly.contains))
    P.counterCsrs.map(a => (a, true))
  }

  /** spm_config selector -> target CSR. */
  val cfgSel: Seq[(Int, Int)] = Seq(
    P.SPM_CFG_SEL_CTL         -> P.CSR_SPM_CTL,
    P.SPM_CFG_SEL_BASE        -> P.CSR_SPM_BASE,
    P.SPM_CFG_SEL_BOUND       -> P.CSR_SPM_BOUND,
    P.SPM_CFG_SEL_BACKING_PTR -> P.CSR_SPM_BACKING_PTR)
  require(cfgSel.toMap == P.spmConfigSelectorCsr, "CacheFlex: spm_config selector map differs from the registry")
  val cfgSelBits: Int = log2Ceil(cfgSel.map(_._1).max + 1)

  private def toExt(s: Seq[(Int, Boolean)]): Seq[ExtCSR] = s.map { case (a, ro) =>
    // The CSRFile enforces privilege from the address encoding: registry CSRs are S-mode (U -> illegal).
    require(CSR.mode(a) == PRV.S, f"CSR 0x$a%x: address-encoded privilege ${CSR.mode(a)} != S")
    require(a >= P.CSR_RANGE_LO && a <= P.CSR_RANGE_HI)
    ExtCSR(a, ro)
  }

  /** ExtCSRs the CSRFile must decode; Nil (nothing elaborated) when neither key is set. */
  def decls(counters: Boolean, cf: Boolean): Seq[ExtCSR] =
    (if (cf) toExt(cfCsrs) else Nil) ++ (if (counters) toExt(counterCsrs) else Nil)
  def declsFor(implicit p: Parameters): Seq[ExtCSR] = decls(p(SpmCountersKey), p(CacheFlexKey).isDefined)

  /** Extra exception causes with a valid tval (core.scala tval_valid): spm_fault in CF profiles. */
  def tvalCauses(implicit p: Parameters): Seq[UInt] =
    if (p(CacheFlexKey).isDefined) Seq(P.SPM_FAULT_CAUSE.U) else Nil

  /** Instantiate the block in the calling (core) module and connect it to the CSRFile ExtCSR ports
    * (`csr.io.extCSRs`). All SPM-unit hook inputs are tied off here; the SPM unit overrides them with
    * later connections. None when no ExtCSRs are configured. */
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
  require(xLen == SpmCsrs.XLEN)
  val XLEN = SpmCsrs.XLEN

  val io = IO(new Bundle {
    val csr    = Flipped(Vec(decls.size, new ExtCSRIO))
    val events = Input(new SpmEvents)
    val cf     = cfParams.map(c => new SpmCsrsCfIO(c))
  })

  private def idx(addr: Int): Int = decls.indexWhere(_.id == addr)
  private def fld(v: UInt, lsb: Int, w: Int): UInt = v(lsb + w - 1, lsb)
  // place a value into its field; bits outside the field (reserved) read 0
  private def place(v: UInt, lsb: Int, w: Int): UInt = (v.pad(w)(w - 1, 0) << lsb).pad(XLEN)(XLEN - 1, 0)

  io.csr.foreach(_.rdata := 0.U)

  //----------------------------------------------------------------------------
  // SPM event counters: monotonic 64-bit, reset 0, read-only
  if (hasCounters) {
    val ev = Map(
      P.CSR_SPM_CNT_LD             -> io.events.ld,
      P.CSR_SPM_CNT_ST             -> io.events.st,
      P.CSR_SPM_CNT_CP             -> io.events.cp,
      P.CSR_SPM_CNT_WB             -> io.events.wb,
      P.CSR_SPM_CNT_CONV_CLEAN     -> io.events.convClean,
      P.CSR_SPM_CNT_CONV_DIRTY     -> io.events.convDirty,
      P.CSR_SPM_CNT_DEALLOC_SPILLS -> io.events.spill)
    require(ev.keySet == SpmCsrs.counterCsrs.map(_._1).toSet)
    for ((a, _) <- SpmCsrs.counterCsrs) {
      val cnt = RegInit(0.U(XLEN.W))
      when (ev(a)) { cnt := cnt + 1.U }
      io.csr(idx(a)).rdata := cnt
    }
  }

  //----------------------------------------------------------------------------
  // CF block
  cfParams.foreach { c =>
    val cf = io.cf.get
    val nWays = c.nWays
    val maxWays = P.L2_MAX_SPM_WAYS
    require(nWays == P.L2_WAYS && maxWays == nWays - P.L2_MIN_CACHE_WAYS)
    require(nWays <= P.SPM_CTL_WAY_MAP_WIDTH && nWays <= P.SPM_STATUS_WAY_MAP_WIDTH && nWays < (1 << P.SPM_STATUS_NWAYS_WIDTH))
    require(vLen / 8 < (1 << P.SPM_STATUS_VLENB_WIDTH))
    require(P.SPM_ISA_VERSION < (1 << P.SPM_STATUS_SPM_ISA_VERSION_WIDTH))
    require(SpmCsrs.faultSubcodes.forall(s => s >= 1 && s <= P.SPM_CTL_FAULT_FLAGS_WIDTH))
    val flagsMask = SpmCsrs.faultFlagsMask.U(P.SPM_CTL_FAULT_FLAGS_WIDTH.W)

    val en         = RegInit(false.B)
    val policy     = RegInit(false.B)     // DEFAULT_POLICY: advisory only, never read by hardware
    val wayMap     = RegInit(0.U(nWays.W))
    val owner      = RegInit(0.U(P.SPM_CTL_OWNER_ID_WIDTH.W))
    val faultFlags = RegInit(0.U(P.SPM_CTL_FAULT_FLAGS_WIDTH.W))
    val base       = RegInit(0.U(XLEN.W))
    val bound      = RegInit(0.U(XLEN.W))
    val backing    = RegInit(0.U(XLEN.W))

    val ctl_rd = place(en, P.SPM_CTL_ENABLE_LSB, P.SPM_CTL_ENABLE_WIDTH) |
                 place(policy, P.SPM_CTL_DEFAULT_POLICY_LSB, P.SPM_CTL_DEFAULT_POLICY_WIDTH) |
                 place(wayMap, P.SPM_CTL_WAY_MAP_LSB, P.SPM_CTL_WAY_MAP_WIDTH) |
                 place(owner, P.SPM_CTL_OWNER_ID_LSB, P.SPM_CTL_OWNER_ID_WIDTH) |
                 place(faultFlags, P.SPM_CTL_FAULT_FLAGS_LSB, P.SPM_CTL_FAULT_FLAGS_WIDTH)
    val status_rd =
      place((vLen / 8).U, P.SPM_STATUS_VLENB_LSB, P.SPM_STATUS_VLENB_WIDTH) |
      place(nWays.U, P.SPM_STATUS_NWAYS_LSB, P.SPM_STATUS_NWAYS_WIDTH) |
      place(wayMap, P.SPM_STATUS_WAY_MAP_LSB, P.SPM_STATUS_WAY_MAP_WIDTH) |
      place(cf.pendingBridges, P.SPM_STATUS_PENDING_BRIDGE_LSB, P.SPM_STATUS_PENDING_BRIDGE_WIDTH) |
      place(P.SPM_ISA_VERSION.U, P.SPM_STATUS_SPM_ISA_VERSION_LSB, P.SPM_STATUS_SPM_ISA_VERSION_WIDTH)

    io.csr(idx(P.CSR_SPM_CTL)).rdata         := ctl_rd
    io.csr(idx(P.CSR_SPM_BASE)).rdata        := base
    io.csr(idx(P.CSR_SPM_BOUND)).rdata       := bound
    io.csr(idx(P.CSR_SPM_BACKING_PTR)).rdata := backing
    io.csr(idx(P.CSR_SPM_STATUS)).rdata      := status_rd

    // CSR instruction write or spm_config to a RW CF CSR: same write logic.
    def wr(addr: Int): (Bool, UInt) = {
      val sel = SpmCsrs.cfgSel.find(_._2 == addr).get._1
      val viaCfg = cf.cfgWrite.valid && cf.cfgWrite.bits.sel === sel.U
      val e = io.csr(idx(addr))
      (e.wen || viaCfg, Mux(viaCfg, cf.cfgWrite.bits.data, e.wdata))
    }

    val (ctl_wen, ctl_wd) = wr(P.CSR_SPM_CTL)
    when (ctl_wen) {
      en         := fld(ctl_wd, P.SPM_CTL_ENABLE_LSB, P.SPM_CTL_ENABLE_WIDTH)
      policy     := fld(ctl_wd, P.SPM_CTL_DEFAULT_POLICY_LSB, P.SPM_CTL_DEFAULT_POLICY_WIDTH)
      owner      := fld(ctl_wd, P.SPM_CTL_OWNER_ID_LSB, P.SPM_CTL_OWNER_ID_WIDTH)
      faultFlags := fld(ctl_wd, P.SPM_CTL_FAULT_FLAGS_LSB, P.SPM_CTL_FAULT_FLAGS_WIDTH) & flagsMask
      // WAY_MAP is set-only WARL: WAY_MAP := old | wdata iff the result is < (1 << nWays) and has
      // popcount <= nWays - 1; otherwise unchanged. Written zeros never clear bits (ways leave SPM mode
      // only through spm_deallocate). Never a trap (csrw and spm_config alike).
      val wm = fld(ctl_wd, P.SPM_CTL_WAY_MAP_LSB, P.SPM_CTL_WAY_MAP_WIDTH)
      val inRange = if (nWays < P.SPM_CTL_WAY_MAP_WIDTH) wm(P.SPM_CTL_WAY_MAP_WIDTH - 1, nWays) === 0.U else true.B
      val merged = wayMap | wm(nWays - 1, 0)
      when (inRange && PopCount(merged) <= maxWays.U) { wayMap := merged }
    }
    val (base_wen, base_wd) = wr(P.CSR_SPM_BASE)
    when (base_wen) { base := base_wd }
    val (bound_wen, bound_wd) = wr(P.CSR_SPM_BOUND)
    when (bound_wen) { bound := bound_wd }
    val (backing_wen, backing_wd) = wr(P.CSR_SPM_BACKING_PTR)
    when (backing_wen) { backing := backing_wd }
    assert(!(cf.cfgWrite.valid && io.csr.map(_.wen).reduce(_||_)),
      "SpmCsrs: spm_config write and CSR instruction write in the same cycle")

    // Hardware update ports (after the software writes: hardware wins on a same-cycle collision).
    when (cf.setFault.valid) {
      val swFlags = Mux(ctl_wen, fld(ctl_wd, P.SPM_CTL_FAULT_FLAGS_LSB, P.SPM_CTL_FAULT_FLAGS_WIDTH) & flagsMask, faultFlags)
      faultFlags := (swFlags | UIntToOH(cf.setFault.bits - 1.U, P.SPM_CTL_FAULT_FLAGS_WIDTH)) & flagsMask
    }
    when (cf.setWayMap.valid) { wayMap := cf.setWayMap.bits }

    cf.state.en      := en
    cf.state.wayMap  := wayMap
    cf.state.owner   := owner
    cf.state.base    := base
    cf.state.bound   := bound
    cf.state.backing := backing
  }
}
