module main(input wire clk, input bit [3:0] a, input bit [3:0] b, input bit [7:0] x, input bit c, input bit d);
  // a zero-extend-then-signed-multiply shape
  wire signed [9:0] p = $signed({1'b0, a}) * $signed({1'b0, b});
  // a signed product sign-extends its operands, an unsigned one does not
  wire signed [3:0] sa = a, sb = b;
  wire signed [7:0] ms = $signed(a) * $signed(b), ms2 = sa * sb;
  wire [7:0] mu = $unsigned(sa) * $unsigned(sb);
  // a 1-bit operand: -1 or 0 when signed, 1 or 0 when unsigned
  wire signed [3:0] cs = $signed(c);
  wire [3:0] cu = $unsigned(c);
  wire lt = $signed(x) < 0;
  // a product of scalars is one bit wide: -1 or 0 when signed; zero-extended first, 0 or 1
  wire signed [3:0] cd = $signed(c * d), cd2 = $signed({1'b0, c * d});
  p_zext_mul: assert property (@(posedge clk) p == 10'(a * b));
  p_signed_mul: assert property (@(posedge clk) ms == ms2);
  p_unsigned_mul: assert property (@(posedge clk) mu == 8'(a) * 8'(b));
  p_bit_signed: assert property (@(posedge clk) cs == (c ? -4'sd1 : 4'sd0));
  p_bit_unsigned: assert property (@(posedge clk) cu == {3'b0, c});
  p_bit_mul: assert property (@(posedge clk) cd == (c && d ? -4'sd1 : 4'sd0));
  p_bit_mul_cat: assert property (@(posedge clk) cd2 == {3'b0, c && d});
  p_lt: assert property (@(posedge clk) lt == x[7]);
  p_ult: assert property (@(posedge clk) !($unsigned($signed(x)) < 0));
  p_gt: assert property (@(posedge clk) ($unsigned(sa) > 4'd7) == (sa < 0));
  p_wrong: assert property (@(posedge clk) $signed(x) >= 0);
`ifdef FOUR
  wire signed [3:0] f = $signed(4'b1x01);
`endif
endmodule
