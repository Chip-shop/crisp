module child(input bit clk, a, b);
  bit q;
  always_ff @(posedge clk) q <= a;
  p: assert property (q |=> b);
endmodule
module main(input bit clk, a, b);
  child c(.clk(clk), .a(a), .b(b));
endmodule
