module main(input bit clk, input bit a [0:1], input logic [2:0] t);
  p: assert property (@(posedge clk) t[3:1] == t[2:0]);
  q: assert property (@(posedge clk) a[2] == 1'b0);
endmodule
