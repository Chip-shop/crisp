module main(input bit clk, input bit a [0:1]);
  p: assert property (@(posedge clk) a[2] == 1'b0);
endmodule
