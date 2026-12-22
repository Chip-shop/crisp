module track(input bit clk, input bit d, output bit q);
  always_ff @(posedge clk) q <= d;

  p_past: assert property (@(posedge clk) 1'b1 |=> q == $past(d, 1));
  p_rose: assert property (@(posedge clk)
    1'b1 |=> ($rose(d) == (!$past(d, 1) && d)));
  p_fell: assert property (@(posedge clk)
    1'b1 |=> ($fell(d) == ($past(d, 1) && !d)));
  p_stable: assert property (@(posedge clk)
    1'b1 |=> ($stable(d) == ($past(d, 1) == d)));
  p_changed: assert property (@(posedge clk)
    1'b1 |=> ($changed(d) == ($past(d, 1) != d)));
  p_bad: assert property (@(posedge clk) 1'b1 |=> q == !$past(d, 1));
endmodule

module main(
  input bit clk,
  input bit d1,
  input bit d2,
  input logic top_l
);
  bit q1, q2;
  track u1(.clk(clk), .d(d1), .q(q1));
  track u2(.clk(clk), .d(d2), .q(q2));

  p_top_past: assert property (@(posedge clk)
    always ((!$past(d1, 1) && d1) implies d1));
  p_two_inst: assert property (@(posedge clk)
    1'b1 |=> ((q1 == $past(d1, 1)) && (q2 == $past(d2, 1))));
  p_two_diff: assert property (@(posedge clk)
    1'b1 |=> ($past(d1, 1) == $past(d2, 1)));
  p_warm_logic: assert property (@(posedge clk)
    1'b1 |=> ($past(top_l, 1) == $past(top_l, 1)));
  p_warm_logic_refute: assert property (@(posedge clk)
    1'b1 |=> ($past(top_l, 1) == top_l));
endmodule
