// $isunknown of a two-state value is 0 (1800-2017 20.9). Two-state storage
// cannot decide it for logic: a property is UNSUPPORTED, and RTL takes a free
// value. The widened select must not send the design to native, which would
// prove `known`.
module child(input clk, input logic [3:0] a, input bit [3:0] b, input [1:0] i);
  typedef struct packed { bit [2:0] x; bit y; } s_t;
  s_t s [2];
  assign s[0] = b, s[1] = ~b;
  wire w = a[i];
  wire x = $isunknown(a);
  two: assert property (@(posedge clk) disable iff ($isunknown(b[0]))
    !$isunknown(b) && !$isunknown(s[1]) && !$isunknown({s[0].x, b}));
  literal: assert property (@(posedge clk) $isunknown(4'b1x0z) && !$isunknown(4'd9));
  sel: assert property (@(posedge clk) w == a[i]);
  always_comb now: assert (!$isunknown(s[0].y));
  known: assert property (@(posedge clk) !$isunknown(a));
  unknown: assert property (@(posedge clk) $isunknown(a));
  free0: assert property (@(posedge clk) !x);
  free1: assert property (@(posedge clk) x);
  wrong: assert property (@(posedge clk) $isunknown(b));
endmodule

module main(input clk, input logic [3:0] a, input bit [3:0] b, input [1:0] i);
  child c(.*);
endmodule
