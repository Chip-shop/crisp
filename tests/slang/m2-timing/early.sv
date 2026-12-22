module main(input wire clk);
  bit [3:0] t = 0;
  always @(posedge clk) if (t < 4'd10) t <= t + 4'd1;
  // The consequent can fail before its last frame.
  early: assert property (@(posedge clk) disable iff (t == 4'd1)
    t == 4'd0 |-> t == 4'd5 ##1 1'b1);
endmodule
