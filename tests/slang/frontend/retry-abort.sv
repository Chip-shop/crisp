checker unused_chk; endchecker module main(input wire clk, input wire r); // retry trigger: retarget when unused checkers are lowered
  bit [3:0] t = 0;
  always @(posedge clk) if (t < 4'd10) t <= t + 4'd1;
  // an unrelated RTL gap: the whole design is retried with the native front end
  wire retained = r;
  timing: assume property (@(posedge clk) r == (t == 4'd3));
  // exact under disable iff: the window [2:4] fails at 4, after the disable at 3
  range_disabled: assert property (@(posedge clk) disable iff (r) t == 4'd1 |-> ##[1:3] t == 4'd6);
  // the same shape in a generate arm that is never elaborated
  if (0) begin : g
    arm: assert property (@(posedge clk) disable iff (r) t == 4'd1 |-> ##1 t == 4'd2);
  end
  // the operand can fail before its last frame: native reports it unsupported
  early: assert property (@(posedge clk) disable iff (r) t == 4'd0 |-> t == 4'd5 ##1 1'b1);
  plain: assert property (@(posedge clk) t <= 4'd10);
endmodule
