module main(input wire clk, data);
  logic good;
  always_ff @(posedge clk) good <= data;
`ifndef OMIT_ASSUME
`ifdef COUNTBITS_GUARD
  guard: assume property (@(posedge clk) $countbits(good, 1'b1) == 0);
`elsif NEGATED_GUARD
  guard: assume property (@(posedge clk) 1'b1 |-> (not good));
`elsif REPEATED_GUARD
  guard: assume property (@(posedge clk) 1'b1 |-> (!good)[*1]);
`elsif TEMPORAL_GUARD
  guard: assume property (@(posedge clk) 1'b1 |-> !good);
`else
  guard: assume property (@(posedge clk) !good);
`endif
`endif
`ifdef UNSUPPORTED_ONLY
  `ifdef COUNTBITS_GUARD
  verdict: assert property (@(posedge clk) $countbits(good, 1'b1) == 0);
  `elsif NEGATED_GUARD
  verdict: assert property (@(posedge clk) 1'b1 |-> (not good));
  `elsif REPEATED_GUARD
  verdict: assert property (@(posedge clk) !good ##1 (!good)[*1]);
  `else
  verdict: assert property (@(posedge clk) !good ##1 !good);
  `endif
`else
  verdict: assert property (@(posedge clk) !good);
`endif
endmodule
