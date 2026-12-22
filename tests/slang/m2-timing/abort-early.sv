module main(input wire clk, input wire c1);
  bit [3:0] t = 0;
  always @(posedge clk) if (t < 4'd10) t <= t + 4'd1;
  timing: assume property (@(posedge clk) c1 == (t == 4'd1));
  // The operand can fail before its last frame.
  early: assert property (@(posedge clk) t == 4'd0 |-> accept_on (c1) (t == 4'd5 ##1 1'b1));
endmodule
