// Latch-based clock gates: a register on the gated clock keeps its value in
// the cycles whose edge the gate blocks.
module gate_cell(input clk_i, en_i, test_en_i, output logic clk_o);
  logic en_latch;
`ifdef TRANSPARENT_HIGH
  always_latch if(clk_i) en_latch = en_i | test_en_i;
`elsif FEEDBACK
  always_latch if(!clk_i) en_latch = en_latch ^ en_i;
`else
  always_latch begin
    if(!clk_i) begin
      en_latch = en_i | test_en_i;
    end
  end
`endif
`ifdef NO_LATCH
  assign clk_o = en_i & clk_i;
`else
  assign clk_o = en_latch & clk_i;
`endif
endmodule
module tc_gate(input logic clk_i, en_i, output logic clk_o);
  logic clk_en;
  always_latch if(clk_i == 1'b0) clk_en <= en_i;
  assign clk_o = clk_i && clk_en;
endmodule
module core(
  input clk, rst_n, input [3:0] d, output logic [3:0] q, plain, n);
  always_ff @(posedge clk or negedge rst_n)
    if(!rst_n) q <= 3; else q <= d;
  always_ff @(posedge clk) plain <= d;
  always @(posedge clk) if(d[0]) n <= n + 1;
  own: assert property (
    @(posedge clk) disable iff(!rst_n) d == 5 |-> d[0]);
  wrong_own: assert property (@(posedge clk) disable iff(!rst_n) d != 5);
  wrong_state: assert property (@(posedge clk) q == 3);
  next: assert property (@(posedge clk) d == 5 |=> plain == 5);
  seen: cover property (@(posedge clk) q == 4);
`ifdef PROCEDURAL
  always_ff @(posedge clk) begin
    now: assert(d != 6);
    later: assert property (d != 6);
  end
`endif
`ifdef HISTORY
  logic [3:0] last;
  always_ff @(posedge clk) last <= $past(d);
`endif
`ifdef NEGEDGE
  logic [3:0] half;
  always_ff @(negedge clk) half <= d;
`endif
endmodule
module main(
  input clk_i, rst_n, en, test, en2, input [3:0] d,
  output logic [3:0] q, plain, n, inner, pulp);
  logic clk, clk2, clk3;
  gate_cell g(.clk_i(clk_i), .en_i(en), .test_en_i(test), .clk_o(clk));
  gate_cell g2(.clk_i(clk), .en_i(en2), .test_en_i(1'b0), .clk_o(clk2));
`ifdef SECOND_CLOCK
  tc_gate g3(.clk_i(test), .en_i(en2), .clk_o(clk3));
`else
  tc_gate g3(.clk_i(clk_i), .en_i(en2), .clk_o(clk3));
`endif
  core c(.clk(clk), .rst_n(rst_n), .d(d), .q(q), .plain(plain), .n(n));
  always_ff @(posedge clk2 or negedge rst_n)
    if(!rst_n) inner <= 0; else inner <= inner + 1;
  always_ff @(posedge clk3) pulp <= d;
`ifdef DATA
  logic data, copy;
  assign data = clk;
  always_ff @(posedge clk_i) copy <= data;
  read: assert property (@(posedge clk_i) !data);
`endif
`ifdef FALLBACK
  logic [3:0] hi, lo;
  always @(posedge clk_i) {hi, lo} += 8'd1;
`endif
  default clocking @(posedge clk_i); endclocking
  hold: assert property (
    rst_n && !(en | test) ##1 rst_n |-> $stable(q));
  load: assert property (
    rst_n && (en | test) ##1 rst_n |-> q == $past(d));
  reset: assert property (!rst_n |-> q == 3);
  reset_off: assert property (
    !rst_n && !(en | test) ##1 rst_n |-> q == 3);
  plain_hold: assert property (!(en | test) ##1 1 |-> plain == $past(plain));
  plain_load: assert property ((en | test) ##1 1 |-> plain == $past(d));
  count: assert property (
    (en | test) && d[0] ##1 1 |-> n == 4'($past(n) + 1));
  count_hold: assert property (
    !(en | test) || !d[0] ##1 1 |-> n == $past(n));
  nested: assert property (
    rst_n && (en | test) && en2 ##1 rst_n |->
    inner == 4'($past(inner) + 1));
  nested_hold: assert property (
    rst_n && !((en | test) && en2) ##1 rst_n |-> $stable(inner));
  pulp_load: assert property (en2 ##1 1 |-> pulp == $past(d));
  pulp_hold: assert property (!en2 ##1 1 |-> pulp == $past(pulp));
  wrong_hold: assert property (rst_n && !en ##1 rst_n |-> $stable(q));
  wrong_load: assert property (rst_n ##1 rst_n |-> q == $past(d));
  wrong_plain: assert property (1 ##1 1 |-> plain == $past(plain));
  wrong_count: assert property (d[0] ##1 1 |-> n == 4'($past(n) + 1));
  wrong_nested: assert property (
    rst_n && en2 ##1 rst_n |-> inner == 4'($past(inner) + 1));
  wrong_nested_hold: assert property (
    rst_n && !en ##1 rst_n |-> $stable(inner));
  wrong_pulp: assert property (1 ##1 1 |-> pulp == $past(d));
  wrong_never: assert property (inner != 2);
endmodule
