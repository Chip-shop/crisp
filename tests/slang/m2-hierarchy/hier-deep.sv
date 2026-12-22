module leaf(input bit clk, a, b);
  p: assert property (@(posedge clk) a |=> b);
endmodule
module mid(input bit clk, a, b);
  leaf l(.clk(clk), .a(a), .b(b));
endmodule
module main(input bit clk, a);
  bit q;
  always_ff @(posedge clk) q <= a;
  mid m(.clk(clk), .a(a), .b(q));
endmodule
