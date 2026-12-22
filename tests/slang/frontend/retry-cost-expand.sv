checker unused_chk; endchecker
module main(input bit clk, a);
  p: assert property (@(posedge clk) always[0:19] always[0:19] a);
endmodule
