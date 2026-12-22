checker unused_chk; endchecker
module main(input bit clk, a, b, d);
  p: assert property (@(posedge clk) not (a ##1 b |-> d));
endmodule
