// CacheFlex bridge: the tile's TL-UL client used by the core-side CacheFlex logic for
//  (a) its dedicated SPM port (the L2's internal SPM aperture, served by the InclusiveCache CacheFlex engine) and
//  (b) coherent 64 B regular-memory reads/writes of spm_cp / spm_wb / deallocation spills (through the inclusive L2,
//      which probes the L1D as needed, so the transfers observe and produce the newest coherent data).
// One transaction is outstanding at a time.
package boom.exu

import chisel3._
import chisel3.util._
import org.chipsalliance.cde.config.Parameters
import freechips.rocketchip.diplomacy._
import freechips.rocketchip.tilelink._
import freechips.rocketchip.cacheflex._

class CacheFlexBridge(implicit p: Parameters) extends LazyModule {
  val node = TLClientNode(Seq(TLMasterPortParameters.v1(Seq(TLMasterParameters.v1(
    name = "cacheflex_bridge", sourceId = IdRange(0, 1))))))

  lazy val module = new CacheFlexBridgeImp(this)
}

class CacheFlexBridgeImp(outer: CacheFlexBridge) extends LazyModuleImp(outer) {
    val io = IO(Flipped(new CacheFlexMemIO))
    val (tl, edge) = outer.node.out(0)
    val beatBytes = edge.manager.beatBytes
    val lgBeat = log2Ceil(beatBytes)
    val lineBytes = CacheFlexParams.L2_LINE_BYTES
    require(beatBytes <= lineBytes)

    object S extends ChiselEnum { val sIdle, sA, sD, sResp = Value }
    val state = RegInit(S.sIdle)
    val req   = Reg(new CacheFlexMemReq)
    val line  = Reg(UInt((8 * lineBytes).W))
    val aBeat = Reg(UInt(8.W))
    val dBeat = Reg(UInt(8.W))

    val lgSize   = req.size
    val nBeats   = Mux(lgSize > lgBeat.U, 1.U << (lgSize - lgBeat.U), 1.U)
    val sizeMask = (1.U(64.W) << lgSize) - 1.U
    val addrAl   = req.addr & ~sizeMask                       // size-aligned address of the access
    val lineOff  = addrAl(log2Ceil(lineBytes) - 1, 0)
    val firstBeatOff = lineOff & ~((beatBytes - 1).U(log2Ceil(lineBytes).W))
    def beatOff(k: UInt) = firstBeatOff + (k << lgBeat)
    val aData = (req.data >> (beatOff(aBeat) << 3))(8 * beatBytes - 1, 0)
    val aMask = (req.mask >> beatOff(aBeat))(beatBytes - 1, 0)

    io.req.ready := state === S.sIdle
    when (io.req.fire) {
      req := io.req.bits
      line := 0.U
      aBeat := 0.U
      dBeat := 0.U
      state := S.sA
    }

    val get = edge.Get(0.U, addrAl, lgSize)._2
    val put = edge.Put(0.U, addrAl, lgSize, aData, aMask)._2
    tl.a.valid := state === S.sA
    tl.a.bits := Mux(req.write, put, get)
    when (tl.a.fire) {
      aBeat := aBeat + 1.U
      when (!req.write || aBeat === nBeats - 1.U) { state := S.sD }
    }

    tl.d.ready := state === S.sD
    when (tl.d.fire) {
      when (!req.write) {
        val sh = beatOff(dBeat) << 3
        val keep = ~((((BigInt(1) << (8 * beatBytes)) - 1).U((8 * lineBytes).W)) << sh)
        line := (line & keep) | (tl.d.bits.data.pad(8 * lineBytes) << sh)
      }
      dBeat := dBeat + 1.U
      when (edge.last(tl.d)) { state := S.sResp }
    }
    assert(!(tl.d.fire && tl.d.bits.denied), "CacheFlex bridge: transaction denied")

    io.resp.valid := state === S.sResp
    io.resp.bits.data := line
    when (io.resp.fire) { state := S.sIdle }

    tl.b.ready := true.B
    tl.c.valid := false.B
    tl.e.valid := false.B
  }
