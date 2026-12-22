module child(input bit clk, a, output bit q);
  always_ff @(posedge clk) q <= a;
endmodule
module main(input bit clk, r, a, b);
  bit q;
  child c(.clk(clk), .a(a), .q(q));
  property p; @(posedge clk) disable iff (r) a |=> b; endproperty
  assert property (p);
endmodule
