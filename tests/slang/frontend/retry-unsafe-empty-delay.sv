checker unused_chk; endchecker
module main(input bit clk, a, b, d);
  p: assert property (@(posedge clk) (a[*0:1] ##1 b[*0:1]) ##[1:2] d |-> a);
endmodule
