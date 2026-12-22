module main(input clk, a, b);
  bit q, en;
`ifdef WAVE
  always_ff @(posedge clk) en <= a;
  always @(posedge (clk & en)) q <= b;
  // A further stage would need a third NBA wave.
  always @(posedge (clk & q)) assert (b);
`elsif FEEDBACK
  always @(posedge (clk & q)) q <= !q;
`elsif ABORT
  p: assert property (@(posedge clk) accept_on (a) reject_on (b) b);
`elsif FINAL
  always_comb begin
    q = b;
    assert final (a);
  end
`elsif ZERO
  always @(posedge clk or posedge b) begin
    if (b) q <= 0; else q <= 1;
    assert #0 (a);
  end
`elsif ARMS
  always @(posedge clk or posedge a or posedge b)
    if (a) q <= 0; else if (b) q <= 1; else q <= !q;
`elsif WAIT
  initial repeat (2) @(posedge clk) q = 1;
`elsif SVA
  p: assert property (@(posedge clk) a |=> @(posedge b) q |-> a);
`else
  always @(a) q = b;
`endif
endmodule
