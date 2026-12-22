// The clock is 0 just before its own rising edge, which is the value that a
// sampled property reads.
module main(input clk);
  wire copy = clk;
  low: assert property (@(posedge clk) !clk);
  high: assert property (@(posedge clk) copy);
endmodule
