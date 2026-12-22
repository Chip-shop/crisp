// Sampling events that --slang-default-clock must refuse: each variant keeps
// today's AssertionNoClock fallback.
module main(input bit clk, input bit other, input bit en, input bit a);
  bit q = 0, m = 0;
  always @(posedge clk) q <= a;
`ifdef BARE_CLK
  always @clk m = a;
`elsif BARE_OTHER
  always @other m = a;
`elsif LEVEL
  always @(clk) m = a;
`elsif IFF
  always @(posedge clk iff en) m <= a;
`endif
  p: assert property (a |=> q);
endmodule
