checker check_input(input bit clk, d);
`ifdef STATE
  bit saved;
`endif
  good: assert property (@(posedge clk) d);
  hit: cover property (@(posedge clk) !d);
  rise: cover sequence (@(posedge clk) !d ##1 d);
endchecker
module main(input bit clk, d);
  bit q = 0;
  always @(posedge clk) begin : sampled
    q = !q;
    // The guard sees the update, while the checker samples the old q.
    if (q) begin : enabled
      check_input pass(clk, !q);
    end
  end
  always_ff @(posedge clk)
    if (!d) check_input fail(clk, d);
    else if (1'b0) check_input never(clk, d);
endmodule
