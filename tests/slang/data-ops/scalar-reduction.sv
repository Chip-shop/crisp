// A reduction of a scalar, also of one that becomes constant only after the
// procedural assignment has been substituted.
module main(input clk, input [3:0] a, b);
  logic x, n;
  always_comb begin
    logic t;
    t = 1;
    x = ^t;
    n = ~^t;
  end
  wire eq = a == b;
  constant: assert property (@(posedge clk) x && !n);
  keep: assert property (@(posedge clk) &eq == eq && |eq == eq && ^eq == eq);
  invert: assert property (@(posedge clk) ~&eq != eq && ~|eq != eq && ~^eq != eq);
  wrong: assert property (@(posedge clk) ^(a == b));
endmodule
