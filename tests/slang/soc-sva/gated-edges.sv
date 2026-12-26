// Edges at root steps 0, 3, 6 and 9. The gate then stays closed.
module main(input bit clk, cancel);
  bit [3:0] step = 0;
  always_ff @(posedge clk) if (step < 10) step <= step + 1'b1;
  wire en = step == 0 || step == 3 || step == 6 || step == 9;
  bit held, shut;
`ifdef SLOTS
  initial assume (!clk);
  // The low phase samples the next enable before the following rise.
  bit low = 1, low_shut = 0;
  always @(negedge clk) begin
    low <= en;
    low_shut <= step == 15;
  end
  assign held = low;
  assign shut = low_shut;
  always_comb assume (cancel == (step == 2 || step == 5));
`else
  always_latch if (!clk) held = en;
  always_latch if (!clk) shut = step == 15;
  pulse: assume property (@(posedge clk) cancel == (step == 2 || step == 5));
`endif
  wire g = clk & held;
  wire stopped = clk & shut;
  bit data = 0, unchanged = 0;
  always_ff @(posedge clk) begin
    data <= step == 1 || step == 2;
    unchanged <= step == 1 || step == 4;
  end
  bit q = 0;
  always_ff @(posedge g) q <= data;
  launch: assert property (@(posedge g) $past(data) |=> step == 9);
  bad_launch: assert property (@(posedge g) $past(data) |=> step == 8);
  abort_first: assert property (@(posedge g) disable iff (!cancel) step == 15);
  cold: assert property (@(posedge g) step == 3 |-> $past(!data, 2));
  no_edges: cover property (@(posedge stopped) 1);
  same_edge: assert property (@(posedge g) step == 3 |-> data);
  pause: assert property (@(posedge g) step == 0 |=> step == 3);
  bug: assert property (@(posedge g) step == 0 |=> step == 1);
  overlap: assert property (@(posedge g) step == 0 |-> ##1 step == 3);
  two: assert property (@(posedge g) step == 0 |-> ##2 step == 6);
  late_bug: assert property (@(posedge g) step == 0 ##2 step == 6 |-> !q);
  past_ok: assert property (@(posedge g) q == $past(data));
  past_bug: assert property (@(posedge g) step == 3 |-> $past(data));
  depth: assert property (@(posedge g) step == 6 |-> $past(step, 2) == 0);
  rise: assert property (@(posedge g) step == 3 |-> $rose(data));
  fall: assert property (@(posedge g) step == 6 |-> $fell(data) && $changed(data));
  stable_ok: assert property (@(posedge g) $stable(unchanged));
  stable_bug: assert property (@(posedge g) step == 3 |-> $stable(data));
  abort_wait: assert property (@(posedge g) disable iff (cancel) step == 0 |=> !data);
  history: assert property (@(posedge g) disable iff (cancel) step == 6 |-> $past(data));
  no_hit: cover property (@(posedge g) disable iff (cancel) step == 0 ##1 data);
  hit: cover property (@(posedge g) step == 0 ##1 data);
  closed: cover property (@(posedge g) step == 10);
  pending: assert property (@(posedge g) step == 9 |=> step == 1);
  always_ff @(posedge g) begin : monitor
    proc_ok: assert property (step == 3 |=> step == 6);
    proc_bad: assert property (step == 3 |=> step == 4);
    proc_hit: cover property (step == 0 ##1 data);
    proc_miss: cover property (step == 9 ##1 data);
    proc_assume: assume property (step == 0 |=> step == 3);
  end
  tick_sample: assert property (@(posedge g) step == 6 |-> $past(data, 1, data));
  explicit_ok: assert property (@(posedge g) q == $past(data, 1, , @(posedge g)));
`ifdef SLOTS
  // Equivalent fixed endpoints for operators outside the slot grammar.
  window: assert property (@(posedge g) step == 0 |-> ##3 ($past(step, 2) == 6 || $past(step) == 6 || step == 6));
  miss: assert property (@(posedge g) step == 0 |-> ##3 ($past(step, 2) == 5 || $past(step) == 5 || step == 5));
  repeat_ok: assert property (@(posedge g) step == 0 |-> !unchanged ##1 !unchanged);
  repeat_bad: assert property (@(posedge g) step == 0 |-> !data ##1 !data);
  comb_ok: assert property (@(posedge g) step == 0 |=> data);
  next_ok: assert property (@(posedge g) step == 0 |-> ##2 step == 6);
  first_ok: assert property (@(posedge g) step == 0 |=> step == 3);
  all_bad: assert property (@(posedge g) step == 0 |-> ##2 step == 3);
  together: assert property (@(posedge g) step == 0 && !unchanged ##1 data && !unchanged |-> step == 3);
  inside_bad: assert property (@(posedge g) step == 0 ##1 data ##1 q |-> step == 9);
  every_bad: assert property (@(posedge g) step == 0 && !unchanged ##1 data && !unchanged |-> step == 6);
  both: assert property (@(posedge g) step == 0 ##1 data ##1 q |-> step == 6);
  either_bad: assert property (@(posedge g) 1 ##2 q |-> step == 3);
  follow_ok: assert property (@(posedge g) !unchanged);
  follow_bad: assert property (@(posedge g) 1 |=> !data);
  rep_range: assert property (@(posedge g) step == 0 |-> !unchanged ##1 !unchanged);
  never: assert property (@(posedge g) !unchanged);
  weak_ok: assert property (@(posedge g) step >= 6 |-> !unchanged);
  // The terminal root state certifies that there can be no further
  // gated edge. Check outstanding strong obligations there.
  bit waiting = 0, seen_data = 0, late_data = 0;
  always_ff @(posedge g) begin
    waiting <= step == 9;
    seen_data <= seen_data || data;
    late_data <= late_data || (step >= 6 && data);
  end
  strong_ok: assert property (@(posedge g) step == 0 |=> data);
  strong_bad: assert property (@(posedge clk) step == 10 |-> !waiting);
  eventually_ok: assert property (@(posedge clk) step == 10 |-> seen_data);
  eventually_bad: assert property (@(posedge clk) step == 10 |-> late_data);
  until_bad: assert property (@(posedge clk) step == 10 |-> late_data);
`else
  window: assert property (@(posedge g) step == 0 |-> ##[1:3] step == 6);
  miss: assert property (@(posedge g) step == 0 |-> ##[1:3] step == 5);
  repeat_ok: assert property (@(posedge g) step == 0 |-> (!unchanged)[*2]);
  repeat_bad: assert property (@(posedge g) step == 0 |-> (!data)[*2]);
  always_comb comb_ok: assert property (@(posedge g) step == 0 |=> data);
  next_ok: assert property (@(posedge g) step == 0 |-> nexttime[2] step == 6);
  first_ok: assert property (@(posedge g) first_match(step == 0 ##[1:3] 1) |-> step == 3);
  all_bad: assert property (@(posedge g) step == 0 ##[1:3] 1 |-> step == 3);
  together: assert property (@(posedge g) ((step == 0 ##1 data) intersect (!unchanged)[*2]) |-> step == 3);
  inside_bad: assert property (@(posedge g) (data within (step == 0 ##2 q)) |-> step == 9);
  every_bad: assert property (@(posedge g) (!unchanged throughout (step == 0 ##1 data)) |-> step == 6);
  both: assert property (@(posedge g) ((step == 0 ##1 data) and (1 ##2 q)) |-> step == 6);
  either_bad: assert property (@(posedge g) ((step == 0 ##1 data) or (1 ##2 q)) |-> step == 3);
  follow_ok: assert property (@(posedge g) 1 #-# !unchanged);
  follow_bad: assert property (@(posedge g) 1 #=# !data);
  rep_range: assert property (@(posedge g) step == 0 |-> (!unchanged)[*2:3]);
  never: assert property (@(posedge g) step == 0 |-> always !unchanged);
  weak_ok: assert property (@(posedge g) step == 6 |-> (!unchanged until data));
`ifdef STRONG
  strong_ok: assert property (@(posedge g) step == 0 |-> s_nexttime data);
  strong_bad: assert property (@(posedge g) step == 9 |-> s_nexttime data);
  eventually_ok: assert property (@(posedge g) step == 0 |-> s_eventually data);
  eventually_bad: assert property (@(posedge g) step == 6 |-> s_eventually data);
  until_bad: assert property (@(posedge g) step == 6 |-> (!unchanged s_until data));
`endif
`endif
endmodule
