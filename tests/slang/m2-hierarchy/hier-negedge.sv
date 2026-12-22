module child(input bit clk, a, output bit q);
  always_ff @(negedge clk) q <= a;
endmodule
module main(input bit clk, a);
  bit q;
  child c(.clk(clk), .a(a), .q(q));
  p: assert property (@(posedge clk) a |=> q);
endmodule
