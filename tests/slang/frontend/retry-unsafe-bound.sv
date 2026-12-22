checker unused_chk; endchecker
module main(input bit clk, b);
  p: assert property (@(posedge clk) s_nexttime[65536] b);
endmodule
