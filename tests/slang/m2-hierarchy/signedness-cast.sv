// $signed and $unsigned in a property are operators, not sampled values.
module child(input logic clk, input logic [3:0] d, output logic [3:0] q);
  logic [3:0] state = 0;
  always_ff @(posedge clk) state <= d;
  assign q = state;
endmodule

module main(input logic clk, input logic [3:0] a, limit,
            output logic [3:0] q);
`ifdef FLAT
  logic [3:0] state = 0;
  always_ff @(posedge clk) state <= a;
  assign q = state;
`else
  child u(.clk, .d(a), .q);
`endif
  property named(logic [3:0] v);
    @(posedge clk) $signed(v) < 0 |-> $unsigned(v) > 4'd7;
  endproperty
  sequence both_low;
    $unsigned(a) < 4'd3 ##1 $unsigned(q) < 4'd3;
  endsequence

  p_bound: assert property (@(posedge clk)
    $unsigned(a) < $unsigned(limit) |=> $unsigned(q) < $unsigned($past(limit)));
  p_signed: assert property (@(posedge clk) $signed(q) < 0 |-> q[3]);
  p_named: assert property (named(q));
  p_sequence: assert property (@(posedge clk) both_low |-> q != 4'd3);
  p_always: assert property (@(posedge clk) always $unsigned(q) <= 4'd15);
  p_bad: assert property (@(posedge clk) 1'b1 |-> $signed(q) >= 0);
`ifdef FLAT
  c_negative: cover property (@(posedge clk) $signed(q) == -4'sd3);
`endif
endmodule
