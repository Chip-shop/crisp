// An unused sequence declaration samples another event.
module main(input bit clk, input bit other, input bit a);
  bit q = 0;
  always @(posedge clk) q <= a;
  sequence unused; @(negedge other) a; endsequence
  p: assert property (a |=> q);
endmodule
