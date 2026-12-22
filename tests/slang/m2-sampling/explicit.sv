module main(input wire clk, other, input bit d, en);
  bit q = 0, first = 0, second = 0;
  always_ff @(posedge clk) begin
    q <= d;
    if (en) begin
      first <= d;
      second <= first;
    end
  end
`ifdef MISMATCH
  bad: assert property (@(posedge clk) $rose(d, @(posedge other)));
`else
  omitted: assert property (@(posedge clk) q == $past(d, , , @(posedge clk)));
  gated: assert property (@(posedge clk) second == $past(d, 2, en, @(posedge clk)));
  edges: assert property (@(posedge clk)
    $rose(d, @(posedge clk)) == (d && !q) &&
    $fell(d, @(posedge clk)) == (!d && q) &&
    $stable(d, @(posedge clk)) == (d == q) &&
    $changed(d, @(posedge clk)) == (d != q));
`endif
endmodule
