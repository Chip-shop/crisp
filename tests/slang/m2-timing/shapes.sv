module main(input wire clk, r3, r4, r5, r9);
  bit [3:0] t = 0;
  always @(posedge clk) if (t < 4'd10) t <= t + 4'd1;
  // the disable conditions are inputs, each true at one frame
  timing: assume property (@(posedge clk)
    r3 == (t == 4'd3) && r4 == (t == 4'd4) && r5 == (t == 4'd5) && r9 == (t == 4'd9));
  // fixed antecedent, fixed-delay consequent: fails at 3
  delay_bad: assert property (@(posedge clk) disable iff (r5)
    t == 4'd1 |-> ##2 t == 4'd4);
  delay_disabled: assert property (@(posedge clk) disable iff (r3)
    t == 4'd1 |-> ##2 t == 4'd4);
  // variable-length antecedent, one-sample consequent: fails at 5
  repeat_bad: assert property (@(posedge clk) disable iff (r9)
    t == 4'd1 ##1 (t != 4'd0) [*0:3] ##1 t == 4'd4 |=> t == 4'd6);
  repeat_disabled: assert property (@(posedge clk) disable iff (r5)
    t == 4'd1 ##1 (t != 4'd0) [*0:3] ##1 t == 4'd4 |=> t == 4'd6);
  // delayed range: no match at 2 or 3, so it fails at 3
  range_bad: assert property (@(posedge clk) disable iff (r4)
    t == 4'd1 |-> ##[1:2] t == 4'd5);
  range_disabled: assert property (@(posedge clk) disable iff (r3)
    t == 4'd1 |-> ##[1:2] t == 4'd5);
endmodule
