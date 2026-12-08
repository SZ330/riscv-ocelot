//******************************************************************************
// CacheFlex unit for BOOM/Ocelot (Stage-A, serialized microarchitecture).
//
//  * Holds the CacheFlex CSR block (spm_ctl, spm_base, spm_bound, spm_backing_ptr, spm_status and the
//    seven read-only 64-bit SPM event counters) that rocket's CSRFile exposes at 0x5C0..0x5CB.
//  * Executes the scalar CacheFlex instructions (spm_config / spm_allocate / spm_deallocate / spm_cp /
//    spm_wb). They are decoded as *unique* uops, so they only execute when the ROB is otherwise empty:
//    no wrong-path side effects are possible, and every legality check happens before any state change
//    (precise spm_fault, cause 24, tval = faulting operand).
//  * spm_cp / spm_wb / preserve spills move data through the L1 D$ (HellaCache port): coherent reads and
//    writes of regular memory, and uncached accesses to the L2's dedicated SPM aperture.
//  * spm_ld / spm_st are executed by the Ocelot vector unit (see OviWrapper); this unit only provides the
//    legality snapshot (vec_ctl) and counts their retirement.
//  * Sideband to the L2 CacheFlex engine (BoringUtils wires, same clock): WAY_MAP, OWNER_ID, command
//    channel (FIND_NEXT / WIPE) and the conversion counters.
//******************************************************************************
package boom.exu

import chisel3._
import chisel3.util._
import chisel3.util.experimental.BoringUtils

import org.chipsalliance.cde.config.Parameters
import freechips.rocketchip.rocket.{CacheFlexCSRIO, HellaCacheIO, PRV}
import freechips.rocketchip.rocket.constants.MemoryOpConstants

import boom.common._
import cacheflex.CacheFlexParams._

class CacheFlexVecCtl extends Bundle {
  val en     = Bool()
  val base   = UInt(64.W)
  val bound  = UInt(64.W)
  val wayMap = UInt(8.W)
}

class CacheFlexUnit(implicit p: Parameters) extends BoomModule with MemoryOpConstants {
  val io = IO(new Bundle {
    val req       = Flipped(Valid(new FuncUnitReq(xLen + 1)))
    val resp      = Decoupled(new ExeUnitResp(xLen))
    val xcpt      = Valid(new Exception)
    val csr       = Flipped(new CacheFlexCSRIO)
    val commit_valids = Input(Vec(coreWidth, Bool()))
    val commit_insts  = Input(Vec(coreWidth, UInt(32.W)))
    val vec_ctl   = Output(new CacheFlexVecCtl)
    val vec_fault = Input(Valid(UInt(8.W)))
    val lsu_idle  = Input(Bool())
    val mem       = new HellaCacheIO
    val busy      = Output(Bool())
  })

  val nWays     = L2_WAYS
  val wayBytes  = L2_WAY_BYTES
  val maxSpm    = L2_MAX_SPM_WAYS
  val vlenb     = vLen / 8

  // ------------------------------------------------------------------ CSR block
  val en        = RegInit(false.B)
  val wayMap    = RegInit(0.U(nWays.W))
  val owner     = RegInit(0.U(8.W))
  val policy    = RegInit(false.B)
  val faultFlg  = RegInit(0.U(8.W))
  val base      = RegInit(0.U(64.W))
  val bound     = RegInit(0.U(64.W))
  val backing   = RegInit(0.U(64.W))
  val cntLd     = RegInit(0.U(64.W))
  val cntSt     = RegInit(0.U(64.W))
  val cntCp     = RegInit(0.U(64.W))
  val cntWb     = RegInit(0.U(64.W))
  val cntSpill  = RegInit(0.U(64.W))
  val convClean = Wire(UInt(64.W)); convClean := 0.U;   BoringUtils.addSink(convClean, "cacheflex_conv_clean")
  val convDirty = Wire(UInt(64.W)); convDirty := 0.U;   BoringUtils.addSink(convDirty, "cacheflex_conv_dirty")
  val engIdle   = Wire(UInt(1.W));  engIdle   := 1.U;   BoringUtils.addSink(engIdle,   "cacheflex_engine_idle")

  def field(v: UInt, lsb: Int) = v << lsb
  val ctl = field(en, CTL_EN_LSB) | field(wayMap, CTL_WAY_MAP_LSB) | field(owner, CTL_OWNER_ID_LSB) |
            field(policy, CTL_POLICY_PRESERVE_LSB) | field(faultFlg, CTL_FAULT_FLAGS_LSB)
  val status = field(vlenb.U(16.W), STATUS_VLENB_LSB) | field(nWays.U(8.W), STATUS_NWAYS_LSB) |
               field(wayMap, STATUS_WAY_MAP_LSB) | field(0.U(8.W), STATUS_PENDING_BRIDGE_LSB) |
               field(SPM_ISA_VERSION.U(8.W), STATUS_ISA_VERSION_LSB) | field(maxSpm.U(8.W), STATUS_MAX_SPM_WAYS_LSB)
  io.csr.rdata := VecInit(Seq(ctl, base, bound, backing, status, cntLd, cntSt, cntCp, cntWb,
                              convClean, convDirty, cntSpill).map(_.asUInt.pad(64)(63, 0)))

  def legalMap(m: UInt) = PopCount(m) <= maxSpm.U
  when (io.csr.wen) {
    switch (io.csr.waddr) {
      is (CSR_SPM_CTL.U) {
        en       := io.csr.wdata(CTL_EN_LSB)
        // set-only WARL: bits can be added (if the result stays legal) but never cleared
        val req  = wayMap | io.csr.wdata(CTL_WAY_MAP_MSB, CTL_WAY_MAP_LSB)
        when (legalMap(req)) { wayMap := req }
        owner    := io.csr.wdata(CTL_OWNER_ID_MSB, CTL_OWNER_ID_LSB)
        policy   := io.csr.wdata(CTL_POLICY_PRESERVE_LSB)
        faultFlg := io.csr.wdata(CTL_FAULT_FLAGS_MSB, CTL_FAULT_FLAGS_LSB)
      }
      is (CSR_SPM_BASE.U)        { base    := io.csr.wdata }
      is (CSR_SPM_BOUND.U)       { bound   := io.csr.wdata }
      is (CSR_SPM_BACKING_PTR.U) { backing := io.csr.wdata }
    }
  }

  io.vec_ctl.en     := en
  io.vec_ctl.base   := base
  io.vec_ctl.bound  := bound
  io.vec_ctl.wayMap := wayMap

  // ------------------------------------------------------------------ retirement counters
  def isSpm(i: UInt, op: Int, f3: Int) = i(6, 0) === op.U && i(14, 12) === f3.U
  cntLd := cntLd + PopCount((io.commit_valids zip io.commit_insts).map { case (v, i) => v && (i === SPM_LD) })
  cntSt := cntSt + PopCount((io.commit_valids zip io.commit_insts).map { case (v, i) => v && (i === SPM_ST) })
  cntCp := cntCp + PopCount((io.commit_valids zip io.commit_insts).map { case (v, i) => v && (i === SPM_CP) })
  cntWb := cntWb + PopCount((io.commit_valids zip io.commit_insts).map { case (v, i) => v && (i === SPM_WB) })

  // ------------------------------------------------------------------ L2 sideband
  val cmdValid = Wire(UInt(1.W));  cmdValid := 0.U
  val cmdBits  = Wire(UInt(32.W)); cmdBits  := 0.U
  val cmdDone  = Wire(UInt(1.W));  cmdDone  := 0.U;    BoringUtils.addSink(cmdDone, "cacheflex_cmd_done")
  val cmdRes   = Wire(UInt(32.W)); cmdRes   := 0.U;    BoringUtils.addSink(cmdRes,  "cacheflex_cmd_result")
  val wayMapOut = Wire(UInt(8.W)); wayMapOut := wayMap; BoringUtils.addSource(wayMapOut, "cacheflex_way_map")
  val ownerOut  = Wire(UInt(8.W)); ownerOut  := owner;  BoringUtils.addSource(ownerOut,  "cacheflex_owner")
  BoringUtils.addSource(cmdValid, "cacheflex_cmd_valid")
  BoringUtils.addSource(cmdBits,  "cacheflex_cmd_bits")

  for (i <- 0 until 8) { when (io.vec_fault.valid && io.vec_fault.bits === (i + 1).U) { faultFlg := faultFlg | (1 << i).U } }

  // ------------------------------------------------------------------ instruction FSM
  val s_idle :: s_drain :: s_check :: s_ld_req :: s_ld_wait :: s_st_req :: s_st_wait :: s_find :: s_gap :: s_wipe :: s_resp :: Nil = Enum(11)
  val state = RegInit(s_idle)
  val r_uop = Reg(new MicroOp)
  val r_rs1 = Reg(UInt(64.W))
  val r_rs2 = Reg(UInt(64.W))
  val r_rd  = Reg(UInt(64.W))
  val inst  = r_uop.inst
  val isCfg   = inst(6, 0) === SPM_CONFIG_OPCODE.U && inst(14, 12) === SPM_CONFIG_FUNCT3.U
  val isAlloc = inst(6, 0) === SPM_ALLOCATE_OPCODE.U && inst(14, 12) === SPM_ALLOCATE_FUNCT3.U
  val isDeal  = inst(6, 0) === SPM_DEALLOCATE_OPCODE.U && inst(14, 12) === SPM_DEALLOCATE_FUNCT3.U
  val isCp    = inst(6, 0) === SPM_CP_OPCODE.U && inst(14, 12) === SPM_CP_FUNCT3.U
  val isWb    = inst(6, 0) === SPM_WB_OPCODE.U && inst(14, 12) === SPM_WB_FUNCT3.U

  // copy engine state: 8 x 8-byte words from src to dst
  val word     = Reg(UInt(4.W))
  val srcAddr  = Reg(UInt(64.W))
  val dstAddr  = Reg(UInt(64.W))
  val dataBuf  = Reg(UInt(64.W))
  val copyKind = Reg(UInt(2.W))           // 0 = cp/wb, 1 = preserve spill
  val dMask    = Reg(UInt(nWays.W))
  val findIdx  = Reg(UInt(14.W))
  val spilled  = Reg(UInt(64.W))

  io.busy := state =/= s_idle

  when (io.req.valid) {
    assert(state === s_idle, "CacheFlex unit received a request while busy (uops must be unique)")
    r_uop := io.req.bits.uop
    r_rs1 := io.req.bits.rs1_data(63, 0)
    r_rs2 := io.req.bits.rs2_data(63, 0)
    state := s_drain
  }

  // fault reporting
  val xcptValid = WireDefault(false.B)
  val xcptCode  = WireDefault(0.U(8.W))
  val xcptTval  = WireDefault(0.U(64.W))
  io.xcpt.valid         := xcptValid
  io.xcpt.bits          := DontCare
  io.xcpt.bits.uop      := r_uop
  io.xcpt.bits.cause    := SPM_FAULT_CAUSE.U
  io.xcpt.bits.badvaddr := xcptTval
  when (xcptValid) {
    for (i <- 0 until 8) { when (xcptCode === (i + 1).U) { faultFlg := faultFlg | (1 << i).U } }
  }

  val capacity = PopCount(wayMap) * wayBytes.U       // bytes of logical SPM currently allocated
  def inDram(a: UInt, len: UInt) = a >= DRAM_BASE.U && (a +& len) <= (DRAM_BASE + DRAM_SIZE).U
  def bridgeCheck(off: UInt, addr: UInt): (Bool, UInt) = {
    val end = off +& BRIDGE_BYTES.U
    val code = Mux(!en, FAULT_NOT_ENABLED.U,
               Mux(off(5, 0) =/= 0.U || addr(5, 0) =/= 0.U, FAULT_MISALIGNED.U,
               Mux(off < base || end > bound || end > capacity || !inDram(addr, BRIDGE_BYTES.U), FAULT_OUT_OF_BOUNDS.U, 0.U)))
    (code =/= 0.U, code)
  }
  def rankOf(w: UInt) = PopCount(wayMap & (UIntToOH(w, nWays) - 1.U))

  switch (state) {
    is (s_drain) {
      // every older vector/scalar memory access (incl. uncached SPM-aperture traffic) must be finished
      when (io.lsu_idle && engIdle.asBool) { state := s_check }
    }
    is (s_check) {
      when (isCfg) {
        val sel = r_rs1
        when (sel > SEL_ENABLE.U) {
          xcptValid := true.B; xcptCode := FAULT_BAD_SELECTOR.U; xcptTval := sel; state := s_idle
        } .otherwise {
          r_rd := MuxLookup(sel, 0.U, Seq(SEL_OWNER_ID.U -> owner, SEL_BASE.U -> base, SEL_BOUND.U -> bound,
                                          SEL_BACKING_PTR.U -> backing, SEL_ENABLE.U -> en))
          switch (sel) {
            is (SEL_OWNER_ID.U)    { owner   := r_rs2(7, 0) }
            is (SEL_BASE.U)        { base    := r_rs2 }
            is (SEL_BOUND.U)       { bound   := r_rs2 }
            is (SEL_BACKING_PTR.U) { backing := r_rs2 }
            is (SEL_ENABLE.U)      { en      := r_rs2(0) }
          }
          state := s_resp
        }
      } .elsewhen (isAlloc) {
        val m = r_rs1(nWays - 1, 0)
        val legal = m =/= 0.U && (r_rs1 >> nWays) === 0.U && (m & wayMap) === 0.U && legalMap(m | wayMap)
        when (!legal) {
          xcptValid := true.B; xcptCode := FAULT_ILLEGAL_BITMAP.U; xcptTval := r_rs1; state := s_idle
        } .otherwise {
          wayMap := wayMap | m           // lazy: no flush, conversion happens on first SPM touch
          r_rd   := wayMap | m
          state  := s_resp
        }
      } .elsewhen (isDeal) {
        val m = r_rs1(nWays - 1, 0)
        val preserve = r_rs1(DEALLOC_PRESERVE_BIT)
        val legal = m =/= 0.U && (r_rs1 >> (DEALLOC_PRESERVE_BIT + 1)) === 0.U && (m & ~wayMap) === 0.U
        val backingOk = backing =/= 0.U && backing(5, 0) === 0.U && inDram(backing, capacity)
        when (!legal) {
          xcptValid := true.B; xcptCode := FAULT_ILLEGAL_BITMAP.U; xcptTval := r_rs1; state := s_idle
        } .elsewhen (preserve && !backingOk) {
          xcptValid := true.B; xcptCode := FAULT_BACKING_INVALID.U; xcptTval := r_rs1; state := s_idle
        } .otherwise {
          dMask   := m
          spilled := 0.U
          findIdx := 0.U
          state   := Mux(preserve, s_find, s_wipe)
        }
      } .elsewhen (isCp || isWb) {
        val off  = Mux(isCp, r_rs2, r_rs1)
        val addr = Mux(isCp, r_rs1, r_rs2)
        val (bad, code) = bridgeCheck(off, addr)
        when (bad) {
          xcptValid := true.B; xcptCode := code; xcptTval := off; state := s_idle
        } .otherwise {
          srcAddr  := Mux(isCp, addr, SPM_APERTURE_BASE.U + off)
          dstAddr  := Mux(isCp, SPM_APERTURE_BASE.U + off, addr)
          word     := 0.U
          copyKind := 0.U
          r_rd     := 0.U
          state    := s_ld_req
        }
      } .otherwise {
        r_rd := 0.U
        state := s_resp
      }
    }
    is (s_find) {
      cmdValid := 1.U
      cmdBits  := Cat(findIdx(12, 0), owner, dMask, CMD_FIND.U(2.W))
      when (cmdDone.asBool) {
        when (cmdRes(31)) {
          val w   = cmdRes(12, 10)
          val set = cmdRes(9, 0)
          val off = rankOf(w) * wayBytes.U + (set << 6)
          srcAddr  := SPM_APERTURE_BASE.U + off
          dstAddr  := backing + off
          word     := 0.U
          copyKind := 1.U
          findIdx  := cmdRes(12, 0) +& 1.U
          state    := s_ld_req
        } .otherwise {
          state := s_gap
        }
      }
    }
    is (s_gap) { state := s_wipe }        // cmd_valid low for one cycle between engine commands
    is (s_wipe) {
      cmdValid := 1.U
      cmdBits  := Cat(0.U(13.W), owner, dMask, CMD_WIPE.U(2.W))
      when (cmdDone.asBool) {
        wayMap   := wayMap & ~dMask
        r_rd     := spilled
        cntSpill := cntSpill + spilled
        state    := s_resp
      }
    }
    is (s_ld_req) { when (io.mem.req.fire) { state := s_ld_wait } }
    is (s_ld_wait) {
      when (io.mem.resp.valid) { dataBuf := io.mem.resp.bits.data; state := s_st_req }
    }
    is (s_st_req) { when (io.mem.req.fire) { state := s_st_wait } }
    is (s_st_wait) {
      when (io.mem.resp.valid) {
        word := word + 1.U
        srcAddr := srcAddr + 8.U
        dstAddr := dstAddr + 8.U
        when (word === (BRIDGE_BYTES / 8 - 1).U) {
          when (copyKind === 1.U) {
            spilled := spilled + 1.U
            state := s_find
          } .otherwise {
            state := s_resp
          }
        } .otherwise {
          state := s_ld_req
        }
      }
    }
    is (s_resp) { when (io.resp.fire) { state := s_idle } }
  }

  // ------------------------------------------------------------------ HellaCache requests
  io.mem.req.valid         := state === s_ld_req || state === s_st_req
  io.mem.req.bits          := DontCare
  io.mem.req.bits.addr     := Mux(state === s_ld_req, srcAddr, dstAddr)
  io.mem.req.bits.tag      := 0.U
  io.mem.req.bits.cmd      := Mux(state === s_ld_req, M_XRD, M_XWR)
  io.mem.req.bits.size     := 3.U
  io.mem.req.bits.signed   := false.B
  io.mem.req.bits.dprv     := PRV.M.U
  io.mem.req.bits.dv       := false.B
  io.mem.req.bits.phys     := true.B
  io.mem.req.bits.no_alloc := false.B
  io.mem.req.bits.no_xcpt  := false.B
  io.mem.req.bits.data     := dataBuf
  io.mem.req.bits.mask     := 0xff.U
  io.mem.s1_kill           := false.B
  io.mem.s1_data           := DontCare
  io.mem.s2_kill           := false.B
  io.mem.keep_clock_enabled := true.B
  assert(!(io.mem.s2_xcpt.asUInt.orR && state =/= s_idle), "CacheFlex unit: memory exception on a bridge access")

  io.resp.valid     := state === s_resp
  io.resp.bits      := DontCare
  io.resp.bits.uop  := r_uop
  io.resp.bits.data := r_rd
  io.resp.bits.fflags.valid := false.B

  def CMD_FIND = 1
  def CMD_WIPE = 2
}
