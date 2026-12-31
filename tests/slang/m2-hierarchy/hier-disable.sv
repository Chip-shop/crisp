// Assertions of a child, as the assertion macros of common_cells write them.
module leaf #(parameter bit OFF = 0) (
  input logic clk, rst_n, clear, test, input logic [3:0] d, output logic [3:0] o);
  logic [3:0] q;
  logic busy = 0, first = 1;
  always_ff @(posedge clk or negedge rst_n)
    if(!rst_n) q <= '0; else q <= clear ? '0 : d;
  always_ff @(posedge clk) busy <= !busy;
  always_ff @(posedge clk) first <= 0;
  assign o = q;
  plain: assert property (@(posedge clk) q == 5 |-> o == 5);
  wrong: assert property (@(posedge clk) q == 5 |-> o == 4);
  tied: assert property (@(posedge clk) disable iff (!rst_n || test || OFF) clear |=> q == 0);
  tied_wrong: assert property (@(posedge clk) disable iff (!rst_n || test) clear |=> q == 1);
  // disable iff reads busy after the clock edge and the body before it, so
  // every second attempt fails (1800-2017 16.12).
  state: assert property (@(posedge clk) disable iff (busy) !busy);
endmodule
module main(input logic clk, rst_n, clear, input logic [3:0] d, output logic [3:0] o);
  leaf l(.clk(clk), .rst_n(rst_n), .clear(clear), .test(1'b0), .d(d), .o(o));
  up: assert property (@(posedge clk) disable iff (!l.rst_n) clear |=> o == 0);
  up_wrong: assert property (@(posedge clk) disable iff (!l.rst_n) clear |=> o == 1);
  up_state: assert property (@(posedge clk) disable iff (l.busy) !l.busy);
  up_first: assert property (@(posedge clk) disable iff (l.first) l.first |=> l.first);
  up_cancel: assert property (@(posedge clk) disable iff (l.busy) 1 |=> l.busy && !l.busy);
endmodule
