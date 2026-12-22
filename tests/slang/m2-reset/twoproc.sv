// Two independent clocks (no reset): a same-tick check on one clock keeps
// "conflicting sampling event". Strict only: native's cycle-based model
// proves it although the second clock may stall.
module main(input clk, other);
  reg x = 0, y = 0;
  always @(posedge clk) x <= !x;
  always @(posedge other) y <= !y;
  p: assert property(@(posedge clk) 1'b1 |-> x == y);
endmodule
