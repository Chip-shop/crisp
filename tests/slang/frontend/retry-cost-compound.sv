checker unused_chk; endchecker
module main(input bit clk, a);
  p: assert property (@(posedge clk) always[0:1] strong(a[*3]));
endmodule
