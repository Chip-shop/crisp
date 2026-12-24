// A reset that is released by a flop cell, as for a lockstep core, with a
// scan bypass.
module flop #(parameter int Width = 1, parameter logic [Width-1:0] Reset = 0)(
  input clk_i, rst_ni, input [Width-1:0] d_i, output logic [Width-1:0] q_o);
  always_ff @(posedge clk_i or negedge rst_ni)
    if(!rst_ni) q_o <= Reset; else q_o <= d_i;
endmodule
module mux(input clk0_i, clk1_i, sel_i, output logic clk_o);
  assign clk_o = (sel_i & clk1_i) | (~sel_i & clk0_i);
endmodule
module shadow(input clk, rst_n, d, output logic [1:0] q);
  always_ff @(posedge clk or negedge rst_n)
    if(!rst_n) q <= 1; else q <= {q[0], d};
endmodule
module main(input clk, rst_n, scan, scan_rst_n, d, output logic [1:0] q);
  logic [3:0] set;
  logic shadow_n;
  flop #(.Width(4), .Reset(4'hA)) f(
    .clk_i(clk), .rst_ni(rst_n), .d_i(4'h5), .q_o(set));
`ifdef SECOND_DRIVER
  wire [3:0] net;
  assign net = set;
  assign net[0] = d;
  mux m(.clk0_i(net[0]), .clk1_i(scan_rst_n), .sel_i(scan), .clk_o(shadow_n));
`else
  mux m(.clk0_i(set[0]), .clk1_i(scan_rst_n), .sel_i(scan), .clk_o(shadow_n));
`endif
  shadow s(.clk, .rst_n(shadow_n), .d, .q);
  default clocking @(posedge clk); endclocking
  held: assert property (!scan && !rst_n |-> q == 1);
  released: assert property (!scan && !rst_n ##1 !scan && rst_n |-> q == 1);
  running: assert property (
    !scan && rst_n ##1 !scan && rst_n ##1 !scan && rst_n |->
    q == {$past(q[0]), $past(d)});
  scanned: assert property (scan && !scan_rst_n |-> q == 1);
  wrong_held: assert property (!rst_n |-> q == 1);
  wrong_released: assert property (
    !scan && !rst_n ##1 !scan && rst_n |-> q == {1'b1, $past(d)});
  wrong_early: assert property (
    !scan && rst_n ##1 !scan && rst_n |-> q == {$past(q[0]), $past(d)});
  wrong_reset: assert property (!scan && !rst_n |-> q == 0);
endmodule
