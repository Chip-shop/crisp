module main(input wire clk, input wire c3);
  bit [3:0] t = 0;
  always @(posedge clk) if (t < 4'd10) t <= t + 4'd1;
  timing: assume property (@(posedge clk) c3 == (t == 4'd3));
  // The front end admits this shape; native judges reject_on by its
  // negation (t == 0 ##1 t == 1 #-# t != 1), which it cannot time exactly.
  rej_timed: assert property (@(posedge clk) reject_on (c3) (t == 4'd0 ##1 t == 4'd1 |-> t == 4'd1));
  plain: assert property (@(posedge clk) t <= 4'd10);
endmodule
