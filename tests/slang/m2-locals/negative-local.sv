module main(input wire clk, d);
  bit good = 0;
  always_ff @(posedge clk) good <= d;
  property block_bad; bit sample_bit; (1'b1, sample_bit=good) |-> $countbits(sample_bit, 1'b1) == 0; endproperty
`ifndef OMIT
  `ifdef RESTRICT
  restrict property (@(posedge clk) block_bad);
  `else
  guard: assume property (@(posedge clk) block_bad);
  `endif
`endif
  keep: assert property (@(posedge clk) good || !good);
  verdict: assert property (@(posedge clk) !good);
endmodule
