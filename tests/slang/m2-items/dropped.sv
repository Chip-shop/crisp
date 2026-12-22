module main(input wire clk, d);
  guard: assume property (@(posedge clk) 1'b1 |-> $countbits(d, 1'b1) == 0);
  safe: assert property (@(posedge clk) d == d);
  counterexample: assert property (@(posedge clk) !d);
  possible: cover property (@(posedge clk) d);
  impossible: cover property (@(posedge clk) d && !d);
endmodule
