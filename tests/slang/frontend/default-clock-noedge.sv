// No sampling event names the clock: no evidence for --slang-default-clock.
module main(input bit clk, input bit a);
  p: assert property (a |=> a);
endmodule
