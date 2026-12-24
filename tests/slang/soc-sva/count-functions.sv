// $onehot, $onehot0 and $countones in an instance below the top, on packed
// structures, array elements and vectors wider than a machine word
module child(input clk, input logic [65:0] v, input logic [3:0] a, input [1:0] i);
  typedef struct packed { logic [2:0] x; logic y; } s_t;
  s_t s;
  logic [3:0] r;
  always_ff @(posedge clk) r <= a;
  logic [3:0] m [4];
  assign s = a;
  for(genvar k = 0; k < 4; k++) assign m[k] = 4'(1 << k);
  record: assert property (@(posedge clk) $onehot(s) == (a inside {1, 2, 4, 8}));
  element: assert property (@(posedge clk) $onehot(m[i]) && $countones(m[i]) == 1);
  wide: assert property (@(posedge clk) $onehot0(v) == ($countones(v) <= 1));
  next: assert property (@(posedge clk) 1 |=> $countones(r) == $countones($past(a)));
  gated: assert property (@(posedge clk) disable iff (!$onehot0(a)) $countones(a) <= 1);
  wrong_record: assert property (@(posedge clk) $onehot(s));
  wrong_wide: assert property (@(posedge clk) $countones(v) != 66);
  wrong_gated: assert property (@(posedge clk) disable iff ($onehot0(a)) $countones(a) == 2);
endmodule

module main(input clk, input logic [65:0] v, input logic [3:0] a, input [1:0] i);
  child c(.*);
endmodule
