module main(input wire clk, input logic r);
  logic [3:0] t = 0;
  always @(posedge clk) if (t < 4'd10) t <= t + 4'd1;
  bit [3:0] u = 0;
  always @(posedge clk) if (u < 4'd10) u <= u + 4'd1;
  // A history frame < 0 is possible: the four-state sample stays rejected.
  zero: assert property (@(posedge clk) $past(t) <= t);
  short: assert property (@(posedge clk) ##1 $past(t, 2) <= t);
  overlap: assert property (@(posedge clk) 1 |-> $past(t) <= t);
  ante: assert property (@(posedge clk) $past(t) == 4'd0 |=> t != 4'd0);
  fusion: assert property (@(posedge clk) (t == 4'd0) [*0:1] ##1 $past(t) <= t);
  abort_cond: assert property (@(posedge clk) accept_on ($past(r)) t != 4'd15);
  cast: assert property (@(posedge clk) $unsigned($past(t)) <= t);
  onehot: assert property (@(posedge clk) $onehot0($past(t)) |-> 1);
  // An empty antecedent match: |=> starts at the attempt's first frame.
  empty_next: assert property (@(posedge clk) 1[*0] |=> $past(t) <= t);
  // empty ##2 s is ##1 s: frame 1 < depth 2.
  empty_d2: assert property (@(posedge clk) 1[*0] ##2 $past(t, 2) <= t);
  // $past only: the edge functions stay rejected at any frame.
  edge_fn: assert property (@(posedge clk) ##1 !$fell(t[0]) || t[0] == 1'b0);
  // Two-state operands are unaffected.
  control: assert property (@(posedge clk) $past(u) <= u);
endmodule
