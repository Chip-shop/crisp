module main(input wire clk);
  bit [3:0] t = 0;
  always_ff @(posedge clk) if (t < 4'd10) t <= t + 4'd1;
  wire start = t == 4'd1;
  wire two = t == 4'd2;
  wire three = t == 4'd3;
  wire four = t == 4'd4;
  wire five = t == 4'd5;
  wire six = t == 4'd6;
  wire seven = t == 4'd7;
  wire run = start || two || three;
  wire hits = two || four || seven;
  wire pair = two || three;
  keep: assert property (@(posedge clk) t <= 4'd10);
`ifdef FIXED
  ok: assert property (@(posedge clk) start ##0 run[*2] |-> two);
  wrong: assert property (@(posedge clk) start ##0 run[*2] |-> three);
`elsif EQUAL
  ok: assert property (@(posedge clk) start ##0 run[*2:2] |=> three);
  wrong: assert property (@(posedge clk) start ##0 run[*2:2] |=> two);
`elsif RANGE
  ok: assert property (@(posedge clk) start ##0 run[*2:3] |-> pair);
  early_only: assert property (@(posedge clk) start ##0 run[*2:3] |-> two);
  late_only: assert property (@(posedge clk) start ##0 run[*2:3] |-> three);
`elsif SUFFIX
  ok: assert property (@(posedge clk) start |-> run[*2:3] ##1 four);
  wrong: assert property (@(posedge clk) start |-> run[*2:3] ##1 five);
`elsif GROUP
  ok: assert property (@(posedge clk) start |=> (hits ##1 !hits)[*2] ##1 six);
  wrong: assert property (@(posedge clk) start |=> (hits ##1 !hits)[*2] ##1 seven);
`elsif GOTO
  ok: assert property (@(posedge clk) start ##1 hits[->2] |-> four);
  wrong: assert property (@(posedge clk) start ##1 hits[->2] |-> five);
`elsif NONCON
  ok: assert property (@(posedge clk) start ##1 hits[=2] |-> (four || five || six));
  no_tail: assert property (@(posedge clk) start ##1 hits[=2] |-> four);
  tail: assert property (@(posedge clk) start ##1 hits[=2] |=> !seven);
`elsif AND
  ok: assert property (@(posedge clk) ((start ##1 two) and (start ##2 three)) |-> three);
  wrong: assert property (@(posedge clk) ((start ##2 three) and (start ##1 two)) |-> two);
`elsif OR
  ok: assert property (@(posedge clk) ((start ##1 two) or (start ##2 three)) |-> pair);
  early_only: assert property (@(posedge clk) ((start ##1 two) or (start ##2 three)) |-> two);
  late_only: assert property (@(posedge clk) ((start ##2 three) or (start ##1 two)) |-> three);
`elsif INTERSECT
  different: assert property (@(posedge clk) ((start ##[1:2] two) intersect (start ##2 three)) |-> four);
  same: assert property (@(posedge clk) ((start ##2 three) intersect (start ##1 two ##1 three)) |-> four);
`elsif WITHIN
  left_ok: assert property (@(posedge clk) start |-> (start within (start ##2 three)));
  right_ok: assert property (@(posedge clk) start |-> (three within (start ##2 three)));
  late: assert property (@(posedge clk) start |-> (four within (start ##2 three)));
  early: assert property (@(posedge clk) two |-> (start within (two ##1 three)));
`elsif THROUGHOUT
  ok: assert property (@(posedge clk) (!four throughout (start ##2 three)) |-> three);
  failed: assert property (@(posedge clk) (!four throughout (start ##2 three)) |-> four);
  low_first: assert property (@(posedge clk) (!start throughout (start ##2 three)) |-> four);
  low_mid: assert property (@(posedge clk) (!two throughout (start ##2 three)) |-> four);
  low_last: assert property (@(posedge clk) (!three throughout (start ##2 three)) |-> four);
`elsif FIRST
  ok: assert property (@(posedge clk) first_match(start ##[1:2] pair) |-> two);
  wrong: assert property (@(posedge clk) first_match(start ##[1:2] pair) |-> three);
  all_matches: assert property (@(posedge clk) start ##[1:2] pair |-> two);
`elsif FIRST_OR
  ok: assert property (@(posedge clk) first_match((start ##2 three) or (start ##1 two)) |=> three);
  wrong: assert property (@(posedge clk) first_match((start ##1 two) or (start ##2 three)) |=> four);
`elsif OVERLAP
  ok: assert property (@(posedge clk) run[*2] |=> (three || four));
  wrong: assert property (@(posedge clk) run[*2] |=> three);
`elsif EARLIER
  wrong: assert property (@(posedge clk) (start || three) |-> run[*2] ##1 four);
`elsif VACUOUS
  ok: assert property (@(posedge clk) (two[*2]) |-> four);
  wrong: assert property (@(posedge clk) start |=> two[*2]);
`elsif WEAK
  ok: assert property (@(posedge clk) start |-> weak(start ##2 three));
  wrong: assert property (@(posedge clk) start |-> weak(start ##2 four));
`elsif STRONG
  ok: assert property (@(posedge clk) start |-> strong(start ##2 three));
  wrong: assert property (@(posedge clk) start |-> strong(start ##2 four));
`elsif BOOLEANS
  conj: assert property (@(posedge clk) (two and pair) |-> two);
  disj: assert property (@(posedge clk) (two or three) |-> two);
`elsif COMPOSE
  ok: assert property (@(posedge clk) ((start ##1 pair) and (start ##1 pair[*2])) |=> four);
  wrong: assert property (@(posedge clk) ((start ##1 pair) and (start ##1 pair[*2])) |=> three);
`endif
endmodule
