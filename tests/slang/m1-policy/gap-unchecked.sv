// A register with an asynchronous reset behind a wildcard case, which widens
// the design, and one property that the slang frontend does not lower: its
// disable condition reads the state of a child.
module leaf(input logic clk, rst_n, input logic [1:0] sel, output logic q);
  logic d;
  logic busy = 0;
  always_comb
    casez (sel)
      2'b1?: d = 1;
      default: d = 0;
    endcase
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) q <= 0; else q <= d;
  always_ff @(posedge clk) busy <= !busy;
  // True in the cycle of the reset only if the reset is asynchronous. Native
  // EBMC reads it as a synchronous one and refutes it.
  now: assert property (@(posedge clk) !rst_n |-> !q);
  wrong: assert property (@(posedge clk) !rst_n |-> q);
endmodule
module main(input logic clk, rst_n, input logic [1:0] sel);
  logic q;
  leaf l(.clk(clk), .rst_n(rst_n), .sel(sel), .q(q));
`ifdef ASSUME
  other: assume property (@(posedge clk) disable iff (l.busy) sel != 3);
`else
  other: assert property (@(posedge clk) disable iff (l.busy) !l.busy);
`endif
endmodule
