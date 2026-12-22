module child(input logic clk, input logic a);
  p: assert property (@(posedge clk) a |=> a);
endmodule

module main(input logic clk, input logic a);
  child c(.clk(clk), .a(a));
endmodule
