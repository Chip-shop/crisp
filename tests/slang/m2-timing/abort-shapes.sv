module main(input wire clk, input wire c2, c3, c4);
  bit [3:0] t = 0;
  always @(posedge clk) if (t < 4'd10) t <= t + 4'd1;
  // the abort conditions are inputs, each true at one frame
  timing: assume property (@(posedge clk)
    c2 == (t == 4'd2) && c3 == (t == 4'd3) && c4 == (t == 4'd4));
  // ##1 t == 5 launched at t == 1 fails at frame 2
  acc_at: assert property (@(posedge clk) t == 4'd1 |-> accept_on (c2) ##1 t == 4'd5);
  acc_after: assert property (@(posedge clk) t == 4'd1 |-> accept_on (c3) ##1 t == 4'd5);
  sacc_at: assert property (@(posedge clk) t == 4'd1 |-> sync_accept_on (c2) ##1 t == 4'd5);
  sacc_after: assert property (@(posedge clk) t == 4'd1 |-> sync_accept_on (c3) ##1 t == 4'd5);
  // ##[1:2] t == 5 launched at t == 1 fails at frame 3
  accr_at: assert property (@(posedge clk) t == 4'd1 |-> accept_on (c3) ##[1:2] t == 4'd5);
  accr_after: assert property (@(posedge clk) t == 4'd1 |-> accept_on (c4) ##[1:2] t == 4'd5);
  // ##[1:2] t == 2 launched at t == 1 succeeds at frame 2
  rej_at: assert property (@(posedge clk) t == 4'd1 |-> reject_on (c2) ##[1:2] t == 4'd2);
  rej_after: assert property (@(posedge clk) t == 4'd1 |-> reject_on (c3) ##[1:2] t == 4'd2);
  srej_at: assert property (@(posedge clk) t == 4'd1 |-> sync_reject_on (c2) ##[1:2] t == 4'd2);
  srej_after: assert property (@(posedge clk) t == 4'd1 |-> sync_reject_on (c3) ##[1:2] t == 4'd2);
  // a bare delayed state under disable iff: the attempt at 4 fails at 7
  dis_bare: assert property (@(posedge clk) disable iff (c3) ##3 t == 4'd5);
endmodule
