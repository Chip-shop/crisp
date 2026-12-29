// A sampled value one tick back on 4-state logic. [design] reset holds the reset in the first cycle only, so a
// disable iff that is true there disables the one attempt that would read the X before the first tick.
module sample_reset(input logic clk, input logic rst, input logic [7:0] d);
  logic [7:0] w, q1, q2;
  assign w = d ^ 8'h5a;
  always_ff @(posedge clk) begin
    q1 <= rst ? 8'd0 : w;
    q2 <= q1;
  end
  p_stable: assert property (@(posedge clk) disable iff (rst) $stable(q1) == (q1 == q2));
  p_changed: assert property (@(posedge clk) disable iff (rst) $changed(q1) == (q1 != q2));
  p_rose: assert property (@(posedge clk) disable iff (rst) $rose(q1) == (q1[0] && !q2[0]));
  p_fell: assert property (@(posedge clk) disable iff (rst) $fell(q1) == (!q1[0] && q2[0]));
  p_past: assert property (@(posedge clk) disable iff (rst) $past(q1, 1) == q2);
  p_bug: assert property (@(posedge clk) disable iff (rst) $stable(q1));
  // Two ticks back, or a first attempt that stays enabled.
  p_depth: assert property (@(posedge clk) disable iff (rst) $past(q1, 2) == $past(q2));
  p_other: assert property (@(posedge clk) disable iff (d[0]) $past(q1) == q2);
  p_always: assert property (@(posedge clk) $past(q1) == q2);
endmodule

module sample_reset_n(input logic clk, input logic rst_n, input logic [7:0] d);
  logic [7:0] q1, q2;
  always_ff @(posedge clk) begin
    q1 <= !rst_n ? 8'd0 : d;
    q2 <= q1;
  end
  p_stable: assert property (@(posedge clk) disable iff (!rst_n) $stable(q1) == (q1 == q2));
  p_bug: assert property (@(posedge clk) disable iff (!rst_n) $stable(q1));
endmodule

// The local check of u reads d as an input of its own top module.
module sample_reset_leaf(input logic clk, input logic rst, input logic [7:0] d);
  logic [7:0] q;
  always_ff @(posedge clk) q <= d;
  p_port: assert property (@(posedge clk) disable iff (rst) q == $past(d));
endmodule

module sample_reset_top(input logic clk, input logic rst, input logic [7:0] d);
  sample_reset_leaf u(.clk(clk), .rst(rst), .d(d));
endmodule

module reset_mid(input logic clk, rst, input logic [7:0] d);
  sample_reset u_leaf(.clk(clk), .rst(rst), .d(d));
endmodule

module reset_tree(input logic clk, rst, input logic [7:0] d);
  reset_mid u_mid(.clk(clk), .rst(rst), .d(d));
endmodule

module reset_mid_n(input logic clk, rst_n, input logic [7:0] d);
  sample_reset_n u_leaf(.clk(clk), .rst_n(rst_n), .d(d));
endmodule

module reset_tree_n(input logic clk, rst_n, input logic [7:0] d);
  reset_mid_n u_mid(.clk(clk), .rst_n(rst_n), .d(d));
  sample_reset_leaf inverted(.clk(clk), .rst(!rst_n), .d(d));
  sample_reset_leaf wrong(.clk(clk), .rst(rst_n), .d(d));
  sample_reset_leaf mixed(.clk(clk), .rst(!rst_n || d[0]), .d(d));
  logic delayed;
  always_ff @(posedge clk) delayed <= !rst_n;
  sample_reset_leaf internal(.clk(clk), .rst(delayed), .d(d));
endmodule

bind reset_mid sample_reset_leaf mon(.clk(clk), .rst(rst), .d(d));
bind reset_tree sample_reset_leaf top_mon(.clk(clk), .rst(rst), .d(d));
