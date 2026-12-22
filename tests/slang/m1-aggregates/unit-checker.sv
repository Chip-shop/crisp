// The compilation-unit checker is the deliberate whole-design retry trigger
// of the retry rows; retarget them once such checkers are lowered.
checker unused_chk; endchecker
module main(input bit clk, a);
  reg r = 0;
  always @(posedge clk) r <= a;
  p: assert property (@(posedge clk) a |=> r);
endmodule
