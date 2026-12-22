checker unused_chk; endchecker module main(input bit clk, rst, a, b, c); // retry trigger: retarget when unused checkers are lowered
  reg r;
  always @(posedge clk) r <= a;
  p: assert property (@(posedge clk) disable iff (rst) (a [*0:$] ##1 b) |=> c);
endmodule
