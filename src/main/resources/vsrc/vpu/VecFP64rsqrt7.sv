/* Hand-written binary64 (SEW=64) vfrsqrt7, RVV 1.0 (128-entry table, same as VecFP32rsqrt7).
 * Interface mirrors VecFP32rsqrt7. Exception flags = {NV,DZ,OF,UF,NX}. */
module VecFP64rsqrt7(
  input  [63:0] io_in,
  input  [2:0]  io_roundingMode,
  output [63:0] io_out,
  output [4:0]  io_exceptionFlags
);
  localparam logic [127:0][6:0] RSQ_TBL = {
    7'h35,
    7'h36,
    7'h37,
    7'h38,
    7'h38,
    7'h39,
    7'h3A,
    7'h3B,
    7'h3B,
    7'h3C,
    7'h3D,
    7'h3E,
    7'h3F,
    7'h3F,
    7'h40,
    7'h41,
    7'h42,
    7'h43,
    7'h44,
    7'h45,
    7'h46,
    7'h46,
    7'h47,
    7'h48,
    7'h49,
    7'h4A,
    7'h4B,
    7'h4C,
    7'h4D,
    7'h4E,
    7'h4F,
    7'h50,
    7'h52,
    7'h53,
    7'h54,
    7'h55,
    7'h56,
    7'h57,
    7'h58,
    7'h5A,
    7'h5B,
    7'h5C,
    7'h5D,
    7'h5F,
    7'h60,
    7'h61,
    7'h63,
    7'h64,
    7'h66,
    7'h67,
    7'h69,
    7'h6A,
    7'h6C,
    7'h6D,
    7'h6F,
    7'h71,
    7'h72,
    7'h74,
    7'h76,
    7'h77,
    7'h79,
    7'h7B,
    7'h7D,
    7'h7F,
    7'h00,
    7'h01,
    7'h01,
    7'h02,
    7'h02,
    7'h03,
    7'h03,
    7'h04,
    7'h04,
    7'h05,
    7'h06,
    7'h06,
    7'h07,
    7'h07,
    7'h08,
    7'h09,
    7'h09,
    7'h0A,
    7'h0A,
    7'h0B,
    7'h0C,
    7'h0C,
    7'h0D,
    7'h0E,
    7'h0E,
    7'h0F,
    7'h10,
    7'h10,
    7'h11,
    7'h12,
    7'h13,
    7'h13,
    7'h14,
    7'h15,
    7'h16,
    7'h17,
    7'h17,
    7'h18,
    7'h19,
    7'h1A,
    7'h1B,
    7'h1C,
    7'h1D,
    7'h1E,
    7'h1E,
    7'h1F,
    7'h20,
    7'h21,
    7'h22,
    7'h23,
    7'h24,
    7'h26,
    7'h27,
    7'h28,
    7'h29,
    7'h2A,
    7'h2B,
    7'h2C,
    7'h2E,
    7'h2F,
    7'h30,
    7'h32,
    7'h33,
    7'h34};

  wire        sign   = io_in[63];
  wire [10:0] expIn  = io_in[62:52];
  wire [51:0] fracIn = io_in[51:0];
  wire expOnes  = &expIn;
  wire expZero  = ~|expIn;
  wire fracZero = ~|fracIn;
  wire isNaN    = expOnes & ~fracZero;
  wire isSNaN   = isNaN & ~fracIn[51];
  wire isInf    = expOnes & fracZero;
  wire isZero   = expZero & fracZero;
  wire isSub    = expZero & ~fracZero;

  // normalize subnormal: lz = leading zeros of the 52-bit fraction (0..51)
  logic [5:0] lz;
  always_comb begin
    lz = 6'd51;
    for (int i = 0; i < 52; i++)
      if (fracIn[i]) lz = 6'(51 - i);
  end
  wire [52:0] sigShl = {fracIn, 1'b0} << lz;
  wire [51:0] sigN = isSub ? sigShl[51:0] : fracIn;                 // drop the leading one
  wire [11:0] expE = isSub ? (12'd0 - {6'b0, lz}) : {1'b0, expIn};  // effective biased exponent (signed)
  wire [6:0]  idx  = {expE[0], sigN[51:46]};
  wire [11:0] expT = 12'd3068 - expE;                               // 3*bias-1-exp, positive
  wire [10:0] outExp = expT[11:1];
  wire [51:0] outFrac = {RSQ_TBL[idx], 45'b0};

  assign io_out = isNaN            ? 64'h7FF8000000000000 :
                  isZero           ? {sign, 11'h7FF, 52'h0} :
                  sign             ? 64'h7FF8000000000000 :
                  isInf            ? 64'h0 :
                                     {1'b0, outExp, outFrac};
  assign io_exceptionFlags = {isSNaN | (~isNaN & ~isZero & sign), isZero, 3'b0};
endmodule
