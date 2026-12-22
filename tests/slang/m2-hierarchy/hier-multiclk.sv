module child(input bit clk, clk2, a, b);
  p: assert property (@(posedge clk) a |=> @(posedge clk2) b);
endmodule
module main(input bit clk, clk2, a, b);
  child c(.clk(clk), .clk2(clk2), .a(a), .b(b));
endmodule
