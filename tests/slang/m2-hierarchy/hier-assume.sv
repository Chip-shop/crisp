module child(input bit clk, a);
  bit q = 0;
  always_ff @(posedge clk) q <= a;
`ifndef NO_ENV
  env: assume property (@(posedge clk) a |=> !a);
`endif
  p: assert property (@(posedge clk) q |-> !a);
endmodule
module main(input bit clk, a);
  child c(.clk(clk), .a(a));
endmodule
