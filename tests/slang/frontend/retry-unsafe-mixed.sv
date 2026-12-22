checker unused_chk; endchecker
module main(input bit clk, a, b, d);
  p: assert property (@(posedge clk) (always[0:19] always[0:19] a) and (not (a ##1 b |-> d)));
endmodule
