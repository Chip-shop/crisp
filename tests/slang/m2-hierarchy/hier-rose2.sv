module child(input bit clk, clk2, a, x);
  p: assert property (@(posedge clk) a |=> $rose(x, @(posedge clk2)));
endmodule
module main(input bit clk, clk2, a, x);
  child c(.clk(clk), .clk2(clk2), .a(a), .x(x));
endmodule
