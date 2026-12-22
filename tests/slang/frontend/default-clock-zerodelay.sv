// A zero-delay initial assignment (slang lowers it) next to an unclocked
// property: the --slang-default-clock scan refuses the #0 timing control, so
// the design keeps today's AssertionNoClock fallback and native decides.
module main(input bit clk, input bit a);
  reg start_reg;
  initial begin
    #0 start_reg = 1'b0;
  end
  always @(posedge clk) start_reg <= start_reg;
  p: assert property (start_reg == 1'b0);
endmodule
