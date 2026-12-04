// RVV 1.0 illegal-instruction checker (purely combinational) for vector
// instructions as they reach tt_vpu_ovi.  See specs/VEC_EXCEPTIONS_SPEC.md sec 2.
//
// Policy: a false "illegal" breaks legal code, a false "legal" is merely
// incomplete.  Anything not explicitly classified below is treated as legal
// (only vill / memory-op / vstart rules apply to it).
module tt_vec_illegal (
  input  logic [31:0] i_inst,
  input  logic        i_vill,
  input  logic [2:0]  i_vsew,    // 0..3 = e8..e64
  input  logic [2:0]  i_vlmul,   // 000=m1 001=m2 010=m4 011=m8 101=mf8 110=mf4 111=mf2
  input  logic [13:0] i_vstart,
  output logic        o_illegal
);

  // ---------------------------------------------------------------- helpers
  // register-group size (in registers) for log2(EMUL); fractional -> 1
  function automatic int grp(input int lg);
    grp = (lg > 0) ? (1 << lg) : 1;
  endfunction

  function automatic bit al(input int r, input int lg);   // r aligned to group
    al = ((r % grp(lg)) == 0);
  endfunction

  function automatic bit ovl(input int a, input int ag, input int b, input int bg);
    ovl = (a < b + bg) && (b < a + ag);
  endfunction

  // RVV 5.2: dest EEW > source EEW: overlap only if source EMUL>=1 and the
  // source sits in the highest-numbered part of the dest group.
  function automatic bit ok_wider(input int vd, input int dg, input int s, input int sg,
                                  input bit s_ge1);
    ok_wider = !ovl(vd, dg, s, sg) || (s_ge1 && (s >= vd) && (s + sg == vd + dg));
  endfunction

  // RVV 5.2: dest EEW < source EEW: overlap only in lowest-numbered part of source.
  function automatic bit ok_narrow2(input int vd, input int dg, input int s, input int sg);
    ok_narrow2 = !ovl(vd, dg, s, sg) || (vd == s);
  endfunction

  localparam int CL_NONE  = 0;
  localparam int CL_NORM  = 1;   // vd,vs2,(vs1) all LMUL, full overlap ok
  localparam int CL_WW    = 2;   // vd 2L, vs2 L, vs1 L
  localparam int CL_WWW   = 3;   // vd 2L, vs2 2L, vs1 L
  localparam int CL_NARR  = 4;   // vd L, vs2 2L, vs1 L
  localparam int CL_CMP   = 5;   // mask dest, vs2/vs1 L
  localparam int CL_RED   = 6;   // vs2 L, vd/vs1 single
  localparam int CL_WRED  = 7;
  localparam int CL_SLUP  = 8;   // vd must not overlap vs2
  localparam int CL_GATH  = 9;   // vd must not overlap vs2/vs1
  localparam int CL_GATH16= 10;
  localparam int CL_COMP  = 11;
  localparam int CL_EXT   = 12;
  localparam int CL_IOTA  = 13;
  localparam int CL_MSET  = 14;  // vmsbf/vmsif/vmsof
  localparam int CL_UNARY = 15;  // vd,vs2 L, no vs1
  localparam int CL_WUN   = 16;  // vd 2L, vs2 L, no vs1
  localparam int CL_NUN   = 17;  // vd L, vs2 2L, no vs1
  localparam int CL_ADC   = 18;  // vadc/vsbc: vd != v0

  // ---------------------------------------------------------------- decode
  wire [5:0] w_f6  = i_inst[31:26];
  wire [4:0] w_vs1 = i_inst[19:15];
  wire [2:0] w_f3  = i_inst[14:12];
  logic ill;
  // widths 001..100 on LOAD-FP/STORE-FP are scalar FP loads/stores (spec sec. 2 item 3): never claimed here
  wire scalar_fp_ldst = (i_inst[6:0] == 7'h07 || i_inst[6:0] == 7'h27) && (w_f3 >= 3'd1 && w_f3 <= 3'd4);
  assign o_illegal = ill && !scalar_fp_ldst;

  always_comb begin : chk
    int opc, f3, f6, vm, vd, vs1, vs2, nf, mop, lumop, width, mew;
    int sw, lm, eg, e, ie, nfp1, kind, cls, ext_k, dg;
    bit il, is_load, vv, vstart_chk, nov0, vmvnr, whole_ld;

    opc = int'(i_inst[6:0]);
    f3 = int'(i_inst[14:12]);
    f6 = int'(i_inst[31:26]);
    vm = int'(i_inst[25]);
    vd = int'(i_inst[11:7]);
    vs1 = int'(i_inst[19:15]);
    vs2 = int'(i_inst[24:20]);
    nf = int'(i_inst[31:29]);
    mew = int'(i_inst[28]);
    mop = int'(i_inst[27:26]);
    lumop = int'(i_inst[24:20]);
    width = f3;
    sw = int'(i_vsew[1:0]);
    case (i_vlmul)
      3'b000: lm = 0;
      3'b001: lm = 1;
      3'b010: lm = 2;
      3'b011: lm = 3;
      3'b101: lm = -3;
      3'b110: lm = -2;
      3'b111: lm = -1;
      default: lm = 0;
    endcase

    il = 1'b0;
    is_load = !i_inst[5];
    vv = (f3 == 0) || (f3 == 1) || (f3 == 2);
    vstart_chk = 1'b0;
    nov0 = 1'b0;
    vmvnr = 1'b0;
    cls = CL_NONE;
    ext_k = 0;
    kind = 0; eg = 0; e = 0; ie = 0; nfp1 = nf + 1; dg = 0; whole_ld = 1'b0;

    if (opc == 7 || opc == 39) begin
      // ------------------------------------------------ vector load/store
      case (width)
        0: eg = 0;
        5: eg = 1;
        6: eg = 2;
        default: eg = 3;
      endcase
      if (mew != 0) il = 1'b1;
      if (mop == 0) begin
        case (lumop)
          0:  kind = 0;
          8:  kind = 1;
          11: kind = 2;
          16: begin kind = 0; if (!is_load) il = 1'b1; end
          default: il = 1'b1;
        endcase
      end else if (mop == 2) kind = 0;   // strided
      else kind = 3;                     // indexed (01/11)
      whole_ld = (kind == 1) && (mop == 0);

      if (!il) begin
        case (kind)
          1: begin  // whole register
            if (vm == 0) il = 1'b1;
            if (!(nf == 0 || nf == 1 || nf == 3 || nf == 7)) il = 1'b1;
            else if ((vd % nfp1) != 0) il = 1'b1;
          end
          2: begin  // mask load/store
            if (width != 0 || vm == 0 || nf != 0) il = 1'b1;
          end
          0: begin  // unit-stride / strided / ff
            e = eg - sw + lm;
            if (e < -3 || e > 3) il = 1'b1;
            else begin
              if (!al(vd, e)) il = 1'b1;
              if (nfp1 > 1 && (nfp1 * grp(e) > 8 || vd + nfp1 * grp(e) > 32)) il = 1'b1;
              if (is_load && vm == 0 && vd == 0) il = 1'b1;
            end
          end
          default: begin  // indexed
            ie = eg - sw + lm;
            dg = nfp1 * grp(lm);
            if (ie < -3 || ie > 3) il = 1'b1;
            else begin
              if (!al(vd, lm)) il = 1'b1;
              if (!al(vs2, ie)) il = 1'b1;
              if (nfp1 > 1 && (dg > 8 || vd + dg > 32)) il = 1'b1;
              if (is_load && vm == 0 && vd == 0) il = 1'b1;
              if (is_load && ovl(vd, dg, vs2, grp(ie))) begin
                if (nfp1 > 1) il = 1'b1;
                else if (ie < lm) il = !ok_wider(vd, grp(lm), vs2, grp(ie), ie >= 0);
                else if (ie > lm) il = !ok_narrow2(vd, grp(lm), vs2, grp(ie));
              end
            end
          end
        endcase
      end
      if (i_vill && !whole_ld) il = 1'b1;
      ill = il;
    end else if (opc == 87 && f3 != 7) begin
      // ------------------------------------------------ OP-V arithmetic
      case (w_f3)
        3'b000, 3'b100, 3'b011: begin  // OPIVV / OPIVX / OPIVI
          case (w_f6)
            6'b000000, 6'b000010, 6'b000011, 6'b000100, 6'b000101, 6'b000110, 6'b000111,
            6'b001001, 6'b001010, 6'b001011,
            6'b100000, 6'b100001, 6'b100010, 6'b100011, 6'b100101,
            6'b101000, 6'b101001, 6'b101010, 6'b101011: cls = CL_NORM;
            6'b100111: begin
              if (f3 == 3) begin
                vmvnr = 1'b1;
                cls = CL_NONE;
              end else cls = CL_NORM;     // vsmul
            end
            6'b001100: cls = CL_GATH;
            6'b001110: cls = (f3 == 0) ? CL_GATH16 : CL_SLUP;
            6'b001111: cls = (f3 == 0) ? CL_NONE : CL_NORM;
            6'b010000, 6'b010010: cls = CL_ADC;
            6'b010001, 6'b010011: cls = CL_CMP;
            6'b010111: begin cls = CL_NORM; nov0 = 1'b1; end
            6'b011000, 6'b011001, 6'b011010, 6'b011011,
            6'b011100, 6'b011101, 6'b011110, 6'b011111: cls = CL_CMP;
            6'b101100, 6'b101101, 6'b101110, 6'b101111: cls = CL_NARR;
            6'b110000, 6'b110001: cls = (f3 == 0) ? CL_WRED : CL_NONE;
            default: cls = CL_NONE;
          endcase
        end
        3'b010, 3'b110: begin  // OPMVV / OPMVX
          case (w_f6)
            6'b000000, 6'b000001, 6'b000010, 6'b000011,
            6'b000100, 6'b000101, 6'b000110, 6'b000111: begin
              if (f3 == 2) begin cls = CL_RED; vstart_chk = 1'b1; end
            end
            6'b001000, 6'b001001, 6'b001010, 6'b001011: cls = CL_NORM;
            6'b001110: if (f3 == 6) cls = CL_SLUP;
            6'b001111: if (f3 == 6) cls = CL_NORM;
            6'b010000: begin  // VWXUNARY0
              if (f3 == 2 && (w_vs1 == 5'b10000 || w_vs1 == 5'b10001)) vstart_chk = 1'b1;
            end
            6'b010010: begin  // VXUNARY0
              if (f3 == 2) begin
                case (w_vs1)
                  5'b00010, 5'b00011: begin cls = CL_EXT; ext_k = 3; end
                  5'b00100, 5'b00101: begin cls = CL_EXT; ext_k = 2; end
                  5'b00110, 5'b00111: begin cls = CL_EXT; ext_k = 1; end
                  default: cls = CL_NONE;
                endcase
              end
            end
            6'b010100: begin  // VMUNARY0
              if (f3 == 2) begin
                case (w_vs1)
                  5'b00001, 5'b00010, 5'b00011: begin cls = CL_MSET; vstart_chk = 1'b1; end
                  5'b10000: begin cls = CL_IOTA; vstart_chk = 1'b1; end
                  5'b10001: cls = CL_UNARY;   // vid.v
                  default: cls = CL_NONE;
                endcase
              end
            end
            6'b010111: if (f3 == 2) begin cls = CL_COMP; vstart_chk = 1'b1; end
            6'b100000, 6'b100001, 6'b100010, 6'b100011,
            6'b100100, 6'b100101, 6'b100110, 6'b100111,
            6'b101001, 6'b101011, 6'b101101, 6'b101111: cls = CL_NORM;
            6'b110000, 6'b110001, 6'b110010, 6'b110011,
            6'b111000, 6'b111010, 6'b111011,
            6'b111100, 6'b111101, 6'b111110, 6'b111111: cls = CL_WW;
            6'b110100, 6'b110101, 6'b110110, 6'b110111: cls = CL_WWW;
            default: cls = CL_NONE;
          endcase
        end
        default: begin  // 3'b001 OPFVV / 3'b101 OPFVF
          case (w_f6)
            6'b000000, 6'b000010, 6'b000100, 6'b000110,
            6'b001000, 6'b001001, 6'b001010,
            6'b100000, 6'b100001, 6'b100100, 6'b100111,
            6'b101000, 6'b101001, 6'b101010, 6'b101011,
            6'b101100, 6'b101101, 6'b101110, 6'b101111: cls = CL_NORM;
            6'b001110: if (f3 == 5) cls = CL_SLUP;
            6'b001111: if (f3 == 5) cls = CL_NORM;
            6'b000001, 6'b000011, 6'b000101, 6'b000111: begin
              if (f3 == 1) begin cls = CL_RED; vstart_chk = 1'b1; end
            end
            6'b110001, 6'b110011: begin
              if (f3 == 1) begin cls = CL_WRED; vstart_chk = 1'b1; end
            end
            6'b010010: begin  // VFUNARY0 conversions
              if (f3 == 1) begin
                case (w_vs1)
                  5'b00000, 5'b00001, 5'b00010, 5'b00011, 5'b00110, 5'b00111: cls = CL_UNARY;
                  5'b01000, 5'b01001, 5'b01010, 5'b01011, 5'b01100,
                  5'b01110, 5'b01111: cls = CL_WUN;
                  5'b10000, 5'b10001, 5'b10010, 5'b10011, 5'b10100,
                  5'b10101, 5'b10110, 5'b10111: cls = CL_NUN;
                  default: cls = CL_NONE;
                endcase
              end
            end
            6'b010011: begin  // VFUNARY1
              if (f3 == 1) begin
                case (w_vs1)
                  5'b00000, 5'b00100, 5'b00101, 5'b10000: cls = CL_UNARY;
                  default: cls = CL_NONE;
                endcase
              end
            end
            6'b010111: if (f3 == 5) begin cls = CL_NORM; nov0 = 1'b1; end
            6'b011000, 6'b011001, 6'b011011, 6'b011100, 6'b011101, 6'b011111: cls = CL_CMP;
            6'b110000, 6'b110010, 6'b111000,
            6'b111100, 6'b111101, 6'b111110, 6'b111111: cls = CL_WW;
            6'b110100, 6'b110110: cls = CL_WWW;
            default: cls = CL_NONE;
          endcase
        end
      endcase

      // vstart
      if (vstart_chk && i_vstart != 14'd0) il = 1'b1;

      // vill: only whole-register moves are exempt
      if (vmvnr) begin
        if (vm == 1 && (vs1 == 0 || vs1 == 1 || vs1 == 3 || vs1 == 7)) begin
          // vs1 field holds simm5 for OPIVI
          if ((vd % (vs1 + 1)) != 0 || (vs2 % (vs1 + 1)) != 0) il = 1'b1;
        end else if (i_vill) il = 1'b1;
      end else if (i_vill) il = 1'b1;

      if (!i_vill) begin
        // widening / narrowing legality
        if (cls == CL_WW || cls == CL_WWW || cls == CL_NARR || cls == CL_WUN || cls == CL_NUN) begin
          if (sw == 3 || lm == 3) il = 1'b1;
        end
        if (cls == CL_WRED && sw == 3) il = 1'b1;

        // alignment + overlap + v0
        case (cls)
          CL_NORM, CL_ADC: begin
            if (!al(vd, lm) || !al(vs2, lm) || (vv && !al(vs1, lm))) il = 1'b1;
            if (cls == CL_ADC && vd == 0) il = 1'b1;
            if (cls == CL_NORM && !nov0 && vm == 0 && vd == 0) il = 1'b1;
          end
          CL_WW: begin
            if (!al(vd, lm + 1) || !al(vs2, lm) || (vv && !al(vs1, lm))) il = 1'b1;
            if (!ok_wider(vd, grp(lm + 1), vs2, grp(lm), lm >= 0)) il = 1'b1;
            if (vv && !ok_wider(vd, grp(lm + 1), vs1, grp(lm), lm >= 0)) il = 1'b1;
            if (vm == 0 && vd == 0) il = 1'b1;
          end
          CL_WWW: begin
            if (!al(vd, lm + 1) || !al(vs2, lm + 1) || (vv && !al(vs1, lm))) il = 1'b1;
            if (vv && !ok_wider(vd, grp(lm + 1), vs1, grp(lm), lm >= 0)) il = 1'b1;
            if (vm == 0 && vd == 0) il = 1'b1;
          end
          CL_NARR: begin
            if (!al(vd, lm) || !al(vs2, lm + 1) || (vv && !al(vs1, lm))) il = 1'b1;
            if (!ok_narrow2(vd, grp(lm), vs2, grp(lm + 1))) il = 1'b1;
            if (vm == 0 && vd == 0) il = 1'b1;
          end
          CL_CMP: begin
            if (!al(vs2, lm) || (vv && !al(vs1, lm))) il = 1'b1;
            if (!ok_narrow2(vd, 1, vs2, grp(lm))) il = 1'b1;
            if (vv && !ok_narrow2(vd, 1, vs1, grp(lm))) il = 1'b1;
          end
          CL_RED: begin
            if (!al(vs2, lm)) il = 1'b1;
          end
          CL_WRED: begin
            if (!al(vs2, lm)) il = 1'b1;
          end
          CL_SLUP: begin
            if (!al(vd, lm) || !al(vs2, lm)) il = 1'b1;
            if (ovl(vd, grp(lm), vs2, grp(lm))) il = 1'b1;
            if (vm == 0 && vd == 0) il = 1'b1;
          end
          CL_GATH: begin
            if (!al(vd, lm) || !al(vs2, lm) || (vv && !al(vs1, lm))) il = 1'b1;
            if (ovl(vd, grp(lm), vs2, grp(lm))) il = 1'b1;
            if (vv && ovl(vd, grp(lm), vs1, grp(lm))) il = 1'b1;
            if (vm == 0 && vd == 0) il = 1'b1;
          end
          CL_GATH16: begin
            ie = 1 - sw + lm;
            if (ie < -3 || ie > 3) il = 1'b1;
            else begin
              if (!al(vd, lm) || !al(vs2, lm) || !al(vs1, ie)) il = 1'b1;
              if (ovl(vd, grp(lm), vs2, grp(lm))) il = 1'b1;
              if (ovl(vd, grp(lm), vs1, grp(ie))) il = 1'b1;
            end
            if (vm == 0 && vd == 0) il = 1'b1;
          end
          CL_COMP: begin
            if (!al(vd, lm) || !al(vs2, lm)) il = 1'b1;
            if (ovl(vd, grp(lm), vs2, grp(lm))) il = 1'b1;
            if (ovl(vd, grp(lm), vs1, 1)) il = 1'b1;
          end
          CL_EXT: begin
            e = lm - ext_k;
            if (sw - ext_k < 0 || e < -3) il = 1'b1;
            else begin
              if (!al(vd, lm) || !al(vs2, e)) il = 1'b1;
              if (!ok_wider(vd, grp(lm), vs2, grp(e), e >= 0)) il = 1'b1;
            end
            if (vm == 0 && vd == 0) il = 1'b1;
          end
          CL_IOTA: begin
            if (!al(vd, lm)) il = 1'b1;
            if (ovl(vd, grp(lm), vs2, 1)) il = 1'b1;
            if (vm == 0 && vd == 0) il = 1'b1;
          end
          CL_MSET: begin
            if (vd == vs2) il = 1'b1;
            if (vm == 0 && vd == 0) il = 1'b1;
          end
          CL_UNARY: begin
            if (!al(vd, lm) || !al(vs2, lm)) il = 1'b1;
            if (vm == 0 && vd == 0) il = 1'b1;
          end
          CL_WUN: begin
            if (!al(vd, lm + 1) || !al(vs2, lm)) il = 1'b1;
            if (!ok_wider(vd, grp(lm + 1), vs2, grp(lm), lm >= 0)) il = 1'b1;
            if (vm == 0 && vd == 0) il = 1'b1;
          end
          CL_NUN: begin
            if (!al(vd, lm) || !al(vs2, lm + 1)) il = 1'b1;
            if (!ok_narrow2(vd, grp(lm), vs2, grp(lm + 1))) il = 1'b1;
            if (vm == 0 && vd == 0) il = 1'b1;
          end
          default: ;
        endcase
      end
      ill = il;
    end else begin
      ill = 1'b0;
    end
  end

endmodule
