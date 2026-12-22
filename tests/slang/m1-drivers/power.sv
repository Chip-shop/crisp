module main(input wire clk, input bit [7:0] a, input bit signed [7:0] s, input bit [3:0] e);
  wire [7:0] sq = a ** 2;
  wire signed [7:0] cube = s ** 3;
  wire [3:0] wrap = 4'd3 ** 3;
  wire [15:0] wide = a ** 2;
  wire [3:0] narrow = a ** 2;
  wire [7:0] full = a ** 8;
  wire [7:0] us = s ** 3;
  // Check a large constant exponent against repeated squaring.
  wire [7:0] p32 = a ** 32;
  wire [7:0] a2 = a * a, a4 = a2 * a2, a8 = a4 * a4, a16 = a8 * a8, a32 = a16 * a16;
  p_const: assert property (@(posedge clk) 2 ** 6 == 64);
  p_sq: assert property (@(posedge clk) sq == 8'(a * a));
  p_cube: assert property (@(posedge clk) cube == 8'(s * s * s));
  p_wrap: assert property (@(posedge clk) wrap == 4'd11);
  p_zero: assert property (@(posedge clk) (a ** 0) == 8'd1);
  p_one: assert property (@(posedge clk) (s ** 1) == s);
  p_negcube: assert property (@(posedge clk) (-8'sd2) ** 3 == -8'sd8);
  p_wide: assert property (@(posedge clk) wide == 16'(a) * 16'(a));
  p_narrow: assert property (@(posedge clk) narrow == 4'(a * a));
  p_zerozero: assert property (@(posedge clk) (8'd0 ** 0) == 8'd1);
  p_full: assert property (@(posedge clk) full == 8'(a * a * a * a * a * a * a * a));
  p_us: assert property (@(posedge clk) us == 8'(s * s * s));
  p_32: assert property (@(posedge clk) p32 == a32);
  p_wrong: assert property (@(posedge clk) sq != 8'd4);
`ifdef SLANG_POWER
  p_var: assert property (@(posedge clk) (a ** e) != 8'd3);
  bit c, c2;
  assign c = a[0];
  assign c2 = c ** 2;
  p_scalar: assert property (@(posedge clk) c2 == c);
  p_neg: assert property (@(posedge clk) (2 ** -1) == 0);
`endif
`ifdef NOLOSS
  // a slang property gap that native decides
  cover property (@(posedge clk) sq == 8'd9);
`endif
endmodule
