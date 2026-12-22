module child(input bit clk, a, output bit q);
  always_ff @(posedge clk) q <= a;
endmodule
module main(input bit clk, a, b);
  bit q;
  child c(.clk(clk), .a(a), .q(q));
  p: assert property (@(posedge clk) a |=> q);
endmodule
