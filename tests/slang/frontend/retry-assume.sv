checker unused_chk; endchecker module main(input wire clk, input wire r); // retry trigger: retarget when unused checkers are lowered
  bit [3:0] t = 0;
  always @(posedge clk) if (t < 4'd10) t <= t + 4'd1;
  wire retained = r;
  timing: assume property (@(posedge clk) r == (t == 4'd3));
  // an assumption native cannot time: refutations that need it are inconclusive
  inexact: assume property (@(posedge clk) disable iff (r) t == 4'd0 |-> t == 4'd5 ##1 1'b1);
  independent: assert property (@(posedge clk) t <= 4'd10);
  dependent: assert property (@(posedge clk) t != 4'd4);
endmodule
