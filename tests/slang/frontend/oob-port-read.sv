module child(input bit clk, input logic [2:0] x);
  p: assert property (@(posedge clk) x[2] == 1'b0);
endmodule
module main(input bit clk, input logic [2:0] t);
  child c(.clk(clk), .x(t[3:1]));
endmodule
