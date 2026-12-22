module main(
  input wire clk,
  input wire rst,
  input logic [3:0] v,
  input bit a,
  input bit b
);
  // Zero replication in RTL (widens design if any property is unsupported).
  wire zero_rep = {{0{1'b0}}, a};

  bit d = 0;
  always_ff @(posedge clk)
    d <= rst ? 1'b0 : zero_rep;

  property p_reductions;
    @(posedge clk) disable iff (rst)
      (|v == (v != 4'd0)) &&
      (&v == (v == 4'hF)) &&
      (~|v == (v == 4'd0)) &&
      (~&v == (v != 4'hF)) &&
      (^v == (v[0] ^ v[1] ^ v[2] ^ v[3])) &&
      (~^v == !(^v)) &&
      (^~v == !(^v)) &&
      ((+v) == v);
  endproperty
  a_reductions: assert property(p_reductions);

  property p_reduction_bad;
    @(posedge clk) disable iff (rst) (|v |-> &v);
  endproperty
  a_reduction_bad: assert property(p_reduction_bad);

  property p_paren_clock;
    (@(posedge clk) s_nexttime ((a && !rst) |-> ##1 d));
  endproperty
  a_paren_clock: assert property(p_paren_clock);

  property p_temporal_ops;
    @(posedge clk)
      ((a implies (a || b)) and
       ((a iff a) or (nexttime (d == d))) and
       (s_nexttime (d == d)) and
       (nexttime[2] (d == d)) and
       (always[0:1] (d == d)) and
       (eventually[0:1] (d == d)));
  endproperty
  a_temporal_ops: assert property(p_temporal_ops);

  property p_implies_bad;
    @(posedge clk) s_nexttime (a implies b);
  endproperty
  a_implies_bad: assert property(p_implies_bad);
endmodule
