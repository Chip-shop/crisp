// --reset holds its signal at the active level in the first frame only.
// A disable condition that is true there disables the one attempt whose
// depth-1 sampled call would read the X before the first tick.
module main(input logic clk, input logic rst, input logic busy, input logic [7:0] d);
  logic [7:0] q1, q2;
  always_ff @(posedge clk) begin
    q1 <= rst ? 8'd0 : d;
    q2 <= q1;
  end
  default clocking @(posedge clk); endclocking
  stable: assert property (disable iff (rst) $stable(q1) == (q1 == q2));
  changed: assert property (disable iff (rst) $changed(q1) == (q1 != q2));
  rose: assert property (disable iff (rst) $rose(q1) == (q1[0] && !q2[0]));
  fell: assert property (disable iff (rst) $fell(q1) == (!q1[0] && q2[0]));
  past: assert property (disable iff (rst) $past(q1) == q2);
  past1: assert property (disable iff (rst) $past(q1, 1) == q2);
  either: assert property (disable iff (busy || rst) $past(q1) == q2);
  property delayed; disable iff (rst) $past(q1) == q2; endproperty
  named: assert property (delayed);
  // The mask leaves the later frames to the check.
  stable_bad: assert property (disable iff (rst) $stable(q1));
  past_bad: assert property (disable iff (rst) $past(q1) == q1);
  // The first attempt stays enabled, or the call reads two ticks back.
  enabled: assert property ($past(q1) == q2);
  other: assert property (disable iff (busy) $past(q1) == q2);
  both: assert property (disable iff (rst && busy) $past(q1) == q2);
  inactive: assert property (disable iff (!rst) $past(q1) == q2);
  deep: assert property (disable iff (rst) $past(q1, 2) == $past(q2));
  gated: assert property (disable iff (rst) $past(q1, 1, busy) == q2);
  sequence held; $stable(q1) ##1 1; endsequence
  earlier: assert property (disable iff (rst) held.triggered |-> q1 == q2);
endmodule

module low(input logic clk, input logic rst_n, input logic [7:0] d);
  logic [7:0] q1, q2;
  always_ff @(posedge clk) begin
    q1 <= !rst_n ? 8'd0 : d;
    q2 <= q1;
  end
  default clocking @(posedge clk); endclocking
  stable: assert property (disable iff (!rst_n) $stable(q1) == (q1 == q2));
  inverted: assert property (disable iff (~rst_n) $past(q1) == q2);
  stable_bad: assert property (disable iff (!rst_n) $stable(q1));
  inactive: assert property (disable iff (rst_n) $past(q1) == q2);
endmodule

// The default disable condition masks the same way.
module inherited(input logic clk, input logic rst, input logic [7:0] d);
  logic [7:0] q1, q2;
  always_ff @(posedge clk) begin
    q1 <= d;
    q2 <= q1;
  end
  default clocking @(posedge clk); endclocking
  default disable iff (rst);
  past: assert property ($past(q1) == q2);
  own: assert property (disable iff (d[0]) $past(q1) == q2);
  always @(posedge clk) if (d[1]) procedural: assert property ($past(q1) == q2);
endmodule
