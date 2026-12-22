module main(input bit clk, a);
  p: assert property (@(posedge clk) always[0:19] always[0:19] a);
  keep: assert property (@(posedge clk) a || !a);
endmodule
