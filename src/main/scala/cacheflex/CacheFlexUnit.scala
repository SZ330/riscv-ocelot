//******************************************************************************
// CacheFlex core-side unit (Ocelot / BOOM).
//
//  * Executes the CacheFlex management and bridge instructions (spm_config, spm_allocate,
//    spm_deallocate, spm_cp, spm_wb) non-speculatively: the RoCC shim only issues them when
//    they are at the ROB head and the LSU (incl. vector load/store queues) has drained
//    ("Stage-A" serialized bridges, MICROARCH_RTL_SPEC 3.2).
//  * Holds the architectural SPM state (spm_ctl/base/bound/backing_ptr and the retired
//    instruction counters) exposed through CSRs 0x5C0..0x5CB.
//  * Talks to the CacheFlex engine inside InclusiveCache through a dedicated sideband
//    (request/response wires, BoringUtils) - no tag match, no coherence probes.
//  * Regular-memory side of spm_cp / spm_wb / preserve spills goes through the coherent L1D
//    (HellaCache port), so it sees the newest stores and is visible to later loads.
//
// Constants come from hw/generated/CacheFlexParams.scala (generated from
// contracts/interface_registry.json).
//******************************************************************************
package boom.cacheflex

import chisel3._
import chisel3.util._
import chisel3.util.experimental.BoringUtils
import org.chipsalliance.cde.config.Parameters
import freechips.rocketchip.tile._
import freechips.rocketchip.rocket._
import freechips.rocketchip.tile.CoreBundle
import cacheflex.{CacheFlexParams => CF}

/** core <-> CacheFlex unit wires (directions from the core's point of view) */
class CacheFlexCoreIO(implicit p: Parameters) extends CoreBundle()(p) {
  val csr_rdata    = Input(Vec(CF.csrLast - CF.csrFirst + 1, UInt(64.W)))
  val csr_wen      = Output(Bool())
  val csr_waddr    = Output(UInt(4.W))
  val csr_wdata    = Output(UInt(64.W))
  val inc_ld       = Output(UInt(3.W))
  val inc_st       = Output(UInt(3.W))
  val lsu_idle     = Output(Bool())
  val fault_commit = Output(Valid(UInt(3.W)))   // an spm_fault trap was taken (fault code)
  val vlenb        = Output(UInt(16.W))
  val pmp          = Output(Vec(nPMPs, new PMP))   // for bridge / spill address permission checks
  // state used by the vector spm_ld / spm_st checks
  val enable       = Input(Bool())
  val base         = Input(UInt(64.W))
  val bound        = Input(UInt(64.W))
  val spm_bytes    = Input(UInt(24.W))          // popcount(WAY_MAP) * way_bytes
  // fault description of the last CacheFlex-unit response
  val last_fault   = Input(Bool())
  val last_code    = Input(UInt(3.W))
  val last_tval    = Input(UInt(64.W))
}

class CacheFlexRoCC(opcodes: OpcodeSet)(implicit p: Parameters) extends LazyRoCC(opcodes) {
  override lazy val module = new CacheFlexRoCCModuleImp(this)
}

class CacheFlexRoCCModuleImp(outer: CacheFlexRoCC)(implicit p: Parameters) extends LazyRoCCModuleImp(outer)
  with HasCoreParameters
{
  val cfio = IO(Flipped(new CacheFlexCoreIO))

  val nWays = CF.l2Ways
  // ------------------------------------------------------------------ architectural state
  val enable   = RegInit(false.B)
  val policy   = RegInit(false.B)
  val wayMap   = RegInit(0.U(nWays.W))
  val owner    = RegInit(0.U(8.W))
  val faults   = RegInit(0.U(6.W))
  val base     = RegInit(0.U(64.W))
  val bound    = RegInit(0.U(64.W))
  val backing  = RegInit(0.U(64.W))
  val cntLd    = RegInit(0.U(64.W))
  val cntSt    = RegInit(0.U(64.W))
  val cntCp    = RegInit(0.U(64.W))
  val cntWb    = RegInit(0.U(64.W))
  val cntSpill = RegInit(0.U(64.W))
  // deferred state syncs to the L2 engine (owner change, WARL WAY_MAP set via CSR write)
  val ownerSync = RegInit(true.B)
  val allocSync = RegInit(0.U(nWays.W))
  // set/clear requests are merged once per cycle (CSR writes may coincide with a sync launch/response)
  val ownerSetReq = WireInit(false.B)
  val ownerLaunch = WireInit(false.B)
  val allocAdd    = WireInit(0.U(nWays.W))
  val allocGrant  = WireInit(0.U(nWays.W))
  ownerSync := (ownerSync && !ownerLaunch) || ownerSetReq
  allocSync := (allocSync & ~allocGrant) | allocAdd
  val convClean = WireInit(0.U(64.W))
  val convDirty = WireInit(0.U(64.W))
  val l2WayMap  = WireInit(0.U(8.W))
  dontTouch(l2WayMap)
  BoringUtils.addSink(convClean, "cf_l2_conv_clean")
  BoringUtils.addSink(convDirty, "cf_l2_conv_dirty")
  BoringUtils.addSink(l2WayMap, "cf_l2_way_map")

  val spmBytes = PopCount(wayMap) << log2Ceil(CF.wayBytes)
  def ctlValue: UInt = {
    val v = WireInit(0.U(64.W))
    v := (enable.asUInt << CF.ctlEnableLsb) | (policy.asUInt << CF.ctlPolicyPreserveLsb) |
         ((wayMap | allocSync) << CF.ctlWayMapLsb) | (owner << CF.ctlOwnerIdLsb) | (faults << CF.ctlFaultBoundsLsb)
    v
  }
  val pendingBridge = WireInit(0.U(8.W))
  val statusValue = (cfio.vlenb << CF.statusVlenbLsb) | (nWays.U(8.W) << CF.statusNwaysLsb) |
    (wayMap << CF.statusWayMapLsb) | (pendingBridge << CF.statusPendingBridgeLsb) |
    (CF.isaVersion.U(8.W) << CF.statusIsaVersionLsb)

  cfio.csr_rdata(0)  := ctlValue
  cfio.csr_rdata(1)  := base
  cfio.csr_rdata(2)  := bound
  cfio.csr_rdata(3)  := backing
  cfio.csr_rdata(4)  := statusValue
  cfio.csr_rdata(5)  := cntLd
  cfio.csr_rdata(6)  := cntSt
  cfio.csr_rdata(7)  := cntCp
  cfio.csr_rdata(8)  := cntWb
  cfio.csr_rdata(9)  := convClean
  cfio.csr_rdata(10) := convDirty
  cfio.csr_rdata(11) := cntSpill
  cfio.enable    := enable
  cfio.base      := base
  cfio.bound     := bound
  cfio.spm_bytes := spmBytes

  // retired vector spm_ld / spm_st (counted by the core at commit)
  cntLd := cntLd + cfio.inc_ld
  cntSt := cntSt + cfio.inc_st

  // sticky fault flags (set when an spm_fault trap is actually taken)
  when (cfio.fault_commit.valid) { faults := faults | UIntToOH(cfio.fault_commit.bits, 6) }

  // ------------------------------------------------------------------ L2 sideband
  class SbReq extends Bundle {   // must match sifive.blocks.inclusivecache.CFReq field order
    val cmd   = UInt(3.W)
    val src   = UInt(1.W)
    val slot  = UInt(13.W)
    val wdata = UInt(512.W)
    val wmask = UInt(64.W)
    val arg   = UInt(64.W)
  }
  val sbReqValid = WireInit(false.B)
  val sbReq      = WireInit(0.U.asTypeOf(new SbReq))
  val sbReqBits  = Wire(UInt((new SbReq).getWidth.W)); sbReqBits := sbReq.asUInt
  val sbReady    = WireInit(false.B)
  val sbRespValid = WireInit(false.B)
  val sbRespData  = WireInit(0.U(512.W))
  val sbRespArg   = WireInit(0.U(64.W))
  val sbRespErr   = WireInit(false.B)
  BoringUtils.addSource(sbReqValid, "cf_sb_req_valid")
  BoringUtils.addSource(sbReqBits, "cf_sb_req_bits")
  BoringUtils.addSink(sbReady, "cf_sb_req_ready")
  BoringUtils.addSink(sbRespValid, "cf_sb_resp_valid")
  BoringUtils.addSink(sbRespData, "cf_sb_resp_data")
  BoringUtils.addSink(sbRespArg, "cf_sb_resp_arg")
  BoringUtils.addSink(sbRespErr, "cf_sb_resp_err")
  val C_RD = 0.U; val C_WR = 1.U; val C_ALLOC = 2.U; val C_FREE = 3.U; val C_SCAN = 4.U; val C_OWNER = 5.U

  // ------------------------------------------------------------------ FSM
  val s_idle :: s_exec :: s_sb :: s_sbwait :: s_memld :: s_memld_wait :: s_memst :: s_memst_wait :: s_resp :: s_sync :: Nil = Enum(10)
  val state = RegInit(s_idle)
  val cmd   = Reg(new RoCCCommand)
  val op    = Reg(UInt(4.W))     // 0 config, 1 alloc, 2 dealloc, 3 cp, 4 wb
  val rdVal = Reg(UInt(64.W))
  val fault = RegInit(false.B)
  val fcode = Reg(UInt(3.W))
  val ftval = Reg(UInt(64.W))
  val lastFault = RegInit(false.B)
  val lastCode  = RegInit(0.U(3.W))
  val lastTval  = RegInit(0.U(64.W))
  // fault description of the response in flight: fault/fcode/ftval stay stable until the next command, which can only
  // start after this op has committed (CacheFlex ops are unique)
  cfio.last_fault := fault
  cfio.last_code  := fcode
  cfio.last_tval  := ftval

  val line   = Reg(Vec(8, UInt(64.W)))
  val qw     = Reg(UInt(4.W))
  val memAddr = Reg(UInt(64.W))
  val slot    = Reg(UInt(13.W))
  val sbCmd   = Reg(UInt(3.W))
  val sbArg   = Reg(UInt(64.W))
  val phase   = Reg(UInt(3.W))   // sub-step inside an op
  val scanFrom = Reg(UInt(14.W))
  val spills   = Reg(UInt(64.W))
  val freeMask = Reg(UInt(nWays.W))


  // CSR writes (spm_ctl, spm_base, spm_bound, spm_backing_ptr) - also used by spm_config
  def legalAlloc(bm: UInt): Bool = bm =/= 0.U && (bm >> nWays) === 0.U && (bm(nWays - 1, 0) & wayMap) === 0.U &&
                                    PopCount(wayMap | bm(nWays - 1, 0)) <= CF.maxSpmWays.U
  def doWrite(sel: UInt, v: UInt): Unit = {
    switch (sel) {
      is (CF.selSpmCtl.U) {
        enable := v(CF.ctlEnableLsb)
        policy := v(CF.ctlPolicyPreserveLsb)
        faults := v(CF.ctlFaultBoundsLsb + 5, CF.ctlFaultBoundsLsb)
        val newOwner = v(CF.ctlOwnerIdLsb + 7, CF.ctlOwnerIdLsb)
        when (newOwner =/= owner) { ownerSetReq := true.B }
        owner := newOwner
        // set-only WARL: clearing bits is ignored, illegal additions are ignored
        val pend = wayMap | allocSync
        val add = v(CF.ctlWayMapLsb + nWays - 1, CF.ctlWayMapLsb) & ~pend
        when (add =/= 0.U && (PopCount(pend | add) <= CF.maxSpmWays.U)) { allocAdd := add }
      }
      is (CF.selSpmBase.U)       { base := v }
      is (CF.selSpmBound.U)      { bound := v }
      is (CF.selSpmBackingPtr.U) { backing := v }
    }
  }
  when (cfio.csr_wen) { doWrite(cfio.csr_waddr, cfio.csr_wdata) }

  io.cmd.ready := state === s_idle && !ownerSync && allocSync === 0.U && !cfio.csr_wen
  io.resp.valid := state === s_resp
  io.resp.bits.rd := cmd.inst.rd
  io.resp.bits.data := Mux(fault, 0.U, rdVal)
  io.busy := state =/= s_idle || ownerSync || allocSync =/= 0.U
  io.interrupt := false.B
  io.mem.req.valid := false.B
  io.mem.req.bits := DontCare
  io.mem.req.bits.addr := memAddr + (qw << 3)
  io.mem.req.bits.tag := 0.U
  io.mem.req.bits.size := 3.U
  io.mem.req.bits.signed := false.B
  io.mem.req.bits.dprv := cmd.status.dprv   // regular-memory side runs at the instruction's data privilege
  io.mem.req.bits.dv := cmd.status.dv
  io.mem.req.bits.phys := op === 2.U   // preserve spills target the physical spm_backing_ptr
  io.mem.req.bits.no_alloc := false.B
  io.mem.req.bits.no_xcpt := false.B
  io.mem.req.bits.data := line(qw(2, 0))
  io.mem.req.bits.mask := 0xff.U
  io.mem.s1_kill := false.B
  io.mem.s1_data.data := line(qw(2, 0))
  io.mem.s1_data.mask := 0xff.U
  io.mem.s2_kill := false.B
  io.mem.keep_clock_enabled := true.B

  sbReqValid := state === s_sb
  sbReq.cmd := sbCmd
  sbReq.src := 1.U
  sbReq.slot := slot
  sbReq.wdata := line.asUInt
  sbReq.wmask := ~0.U(64.W)
  sbReq.arg := sbArg

  val funct3  = Cat(cmd.inst.xd, cmd.inst.xs1, cmd.inst.xs2)
  val isCust1 = cmd.inst.opcode === CF.opcCustom1.U
  val rs1 = cmd.rs1
  val rs2 = cmd.rs2

  // Regular-memory targets are validated *before* any access (the L1 port cannot report access exceptions):
  // PMA = inside main memory, PMP = permission at the instruction's data privilege.
  val memBase = p(freechips.rocketchip.subsystem.ExtMem).map(_.master.base).getOrElse(BigInt(0x80000000L))
  val memSize = p(freechips.rocketchip.subsystem.ExtMem).map(_.master.size).getOrElse(BigInt(0x10000000L))
  def inMem(a: UInt, len: UInt): Bool = a >= memBase.U && (a +& len) <= (memBase + memSize).U
  val pmpA = Module(new PMPChecker(6))          // bridge regular-memory operand (64 B)
  pmpA.io.pmp  := cfio.pmp
  pmpA.io.prv  := cmd.status.dprv
  pmpA.io.size := 6.U
  pmpA.io.addr := 0.U
  val pmpB = Module(new PMPChecker(6))          // preserve-spill target range [backing, backing + spm bytes)
  pmpB.io.pmp  := cfio.pmp
  pmpB.io.prv  := cmd.status.dprv
  pmpB.io.size := 6.U
  pmpB.io.addr := Mux(state === s_sync, memAddr, backing)
  def bridgeCheck(off: UInt, addr: UInt, isWrite: Boolean): (Bool, UInt, UInt) = {
    pmpA.io.addr := addr
    val misal = off(5, 0) =/= 0.U || addr(5, 0) =/= 0.U
    val oob   = off < base || (off +& 64.U) > bound || (off +& 64.U) > spmBytes
    val denied = !inMem(addr, 64.U) || (if (isWrite) !pmpA.io.w else !pmpA.io.r)
    val f     = !enable || misal || oob || denied
    val code  = Mux(!enable, CF.faultDisabled.U, Mux(misal, CF.faultAlign.U, Mux(oob, CF.faultBounds.U, CF.faultAccess.U)))
    val tval  = Mux(misal && off(5, 0) === 0.U, addr, Mux(!misal && !oob, addr, off))
    (f, code, tval)
  }

  def raise(code: UInt, tval: UInt): Unit = { fault := true.B; fcode := code; ftval := tval; state := s_resp }

  switch (state) {
    is (s_idle) {
      when (ownerSync) {
        sbCmd := C_OWNER; sbArg := owner; ownerLaunch := true.B; op := 15.U; state := s_sb
      } .elsewhen (allocSync =/= 0.U) {
        sbCmd := C_ALLOC; sbArg := allocSync | (owner << 8); op := 14.U; state := s_sb   // granted bits cleared on response
      } .elsewhen (io.cmd.fire) {
        cmd := io.cmd.bits
        fault := false.B
        rdVal := 0.U
        phase := 0.U
        state := s_exec
      }
    }
    is (s_exec) {
      when (isCust1) {
        switch (funct3) {
          is (CF.f3SpmConfig.U) {
            op := 0.U
            rdVal := MuxLookup(rs1, 0.U, Seq(CF.selSpmCtl.U -> ctlValue, CF.selSpmBase.U -> base,
                                              CF.selSpmBound.U -> bound, CF.selSpmBackingPtr.U -> backing))
            doWrite(rs1, rs2)
            state := s_resp
          }
          is (CF.f3SpmAllocate.U) {
            op := 1.U
            when (!legalAlloc(rs1)) { raise(CF.faultBitmap.U, rs1) }
            .otherwise { sbCmd := C_ALLOC; sbArg := rs1(nWays - 1, 0) | (owner << 8); state := s_sb }
          }
          is (CF.f3SpmDeallocate.U) {
            op := 2.U
            val bm = rs1(nWays - 1, 0)
            val preserve = rs1(CF.deallocPreserveBit)
            val bad = bm === 0.U || (rs1 >> (CF.deallocPreserveBit + 1)) =/= 0.U || (bm & ~wayMap) =/= 0.U
            freeMask := bm
            spills := 0.U
            when (bad) { raise(CF.faultBitmap.U, rs1) }
            .elsewhen (preserve && (backing === 0.U || backing(5, 0) =/= 0.U || !inMem(backing, spmBytes))) { raise(CF.faultBacking.U, backing) }
            .elsewhen (preserve) { memAddr := backing; state := s_sync }   // PMP pre-sweep of every spill target line
            .otherwise { sbCmd := C_FREE; sbArg := bm; phase := 3.U; state := s_sb }
          }
        }
      } .otherwise {
        switch (funct3) {
          is (CF.f3SpmCp.U) {          // rs1 = reg_addr, rs2 = spm_off
            op := 3.U
            val (f, c, t) = bridgeCheck(rs2, rs1, false)
            when (f) { raise(c, t) }
            .otherwise { memAddr := rs1; slot := rs2(18, 6); qw := 0.U; state := s_memld }
          }
          is (CF.f3SpmWb.U) {          // rs1 = spm_off, rs2 = reg_addr
            op := 4.U
            val (f, c, t) = bridgeCheck(rs1, rs2, true)
            when (f) { raise(c, t) }
            .otherwise { memAddr := rs2; slot := rs1(18, 6); sbCmd := C_RD; sbArg := 0.U; state := s_sb }
          }
        }
      }
    }
    is (s_sb) {
      when (sbReady) { state := s_sbwait }
    }
    is (s_sbwait) {
      when (sbRespValid) {
        switch (op) {
          is (15.U) { state := s_idle }                                   // owner sync
          is (14.U) { wayMap := sbRespArg(nWays - 1, 0); allocGrant := sbArg(nWays - 1, 0); state := s_idle } // CSR WAY_MAP set
          is (1.U)  { wayMap := sbRespArg(nWays - 1, 0); rdVal := sbRespArg(nWays - 1, 0); state := s_resp }
          is (3.U)  { when (sbRespErr) { raise(CF.faultBounds.U, slot << 6) } .otherwise { cntCp := cntCp + 1.U; state := s_resp } }
          is (4.U)  {                                                       // spm_wb: slot read -> store to memory
            for (i <- 0 until 8) { line(i) := sbRespData(64 * i + 63, 64 * i) }
            qw := 0.U
            when (sbRespErr) { raise(CF.faultBounds.U, slot << 6) } .otherwise { state := s_memst }
          }
          is (2.U)  {
            switch (phase) {
              is (1.U) {   // scan result
                when (sbRespArg(31, 0) === "hFFFFFFFF".U) { sbCmd := C_FREE; sbArg := freeMask; phase := 3.U; state := s_sb }
                .otherwise {
                  slot := sbRespArg(12, 0)
                  scanFrom := sbRespArg(13, 0) + 1.U
                  sbCmd := C_RD; sbArg := 0.U; phase := 2.U; state := s_sb
                }
              }
              is (2.U) {   // slot data -> spill to backing + logical_off
                for (i <- 0 until 8) { line(i) := sbRespData(64 * i + 63, 64 * i) }
                memAddr := backing + (slot << 6)
                qw := 0.U
                state := s_memst
              }
              is (3.U) {   // ways returned
                wayMap := sbRespArg(nWays - 1, 0)
                rdVal := spills
                state := s_resp
              }
            }
          }
        }
      }
    }
    is (s_memld) {
      io.mem.req.valid := true.B
      io.mem.req.bits.cmd := M_XRD
      when (io.mem.req.fire) { state := s_memld_wait }
    }
    is (s_memld_wait) {
      when (io.mem.resp.valid) {
        line(qw(2, 0)) := io.mem.resp.bits.data
        qw := qw + 1.U
        when (qw === 7.U) { sbCmd := C_WR; sbArg := 0.U; state := s_sb } .otherwise { state := s_memld }
      }
    }
    is (s_memst) {
      io.mem.req.valid := true.B
      io.mem.req.bits.cmd := M_XWR
      when (io.mem.req.fire) { state := s_memst_wait }
    }
    is (s_memst_wait) {
      when (io.mem.resp.valid) {
        qw := qw + 1.U
        when (qw === 7.U) {
          when (op === 4.U) { cntWb := cntWb + 1.U; state := s_resp }
          .otherwise {     // preserve spill of one slot done: continue scanning
            cntSpill := cntSpill + 1.U
            spills := spills + 1.U
            sbCmd := C_SCAN
            sbArg := Cat(owner, freeMask, 0.U(2.W), scanFrom)
            phase := 1.U
            state := s_sb
          }
        } .otherwise { state := s_memst }
      }
    }
    is (s_sync) {   // preserve-dealloc: check PMP write permission of every 64 B spill target before any side effect
      when (!pmpB.io.w) { raise(CF.faultBacking.U, backing) }
      .elsewhen ((memAddr + 64.U) >= (backing + spmBytes)) {
        scanFrom := 0.U; phase := 1.U; sbCmd := C_SCAN; sbArg := Cat(owner, freeMask, 0.U(3.W), 0.U(13.W)); state := s_sb
      } .otherwise { memAddr := memAddr + 64.U }
    }
    is (s_resp) {
      when (io.resp.fire) {
        lastFault := fault
        lastCode := fcode
        lastTval := ftval
        state := s_idle
      }
    }
  }
  pendingBridge := (state =/= s_idle && (op === 3.U || op === 4.U)).asUInt
}
