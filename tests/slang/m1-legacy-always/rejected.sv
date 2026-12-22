module main(input wire clk, en, d, output reg q);
`ifdef BOTH_EDGES
  always @(edge clk) q <= d;
`elsif QUALIFIED_EVENT
  always @(posedge clk iff en) q <= d;
`elsif NESTED_EVENT
  always @(posedge clk) @(negedge clk) q <= d;
`elsif DELAY_EVENT
  always #5 q <= d;
`else
  always begin
    @(posedge clk) q <= d;
  end
`endif
  p: assert property (@(posedge clk) !q);
endmodule
