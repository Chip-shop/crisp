module main(input wire clk, d);
  property required; d; endproperty
`ifndef OMIT
  `ifdef RESTRICT
    restrict property (@(posedge clk) required);
  `else
    guard: assume property (@(posedge clk) required);
  `endif
`endif
  keep: assert property (@(posedge clk) d || !d);
  verdict: assert property (@(posedge clk) d);
endmodule
