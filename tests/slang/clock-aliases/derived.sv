module main(input wire clk, en, input bit d);
`ifdef GATED
  wire g = clk & en;
`else
  wire g = clk;
`endif
  bit q = 0;
  always_ff @(posedge g) q <= d;
  follows: assert property (@(posedge g) q == $past(d));
endmodule
