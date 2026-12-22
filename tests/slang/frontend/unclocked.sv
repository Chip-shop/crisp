// An unclocked named property asserted in a design whose registers all
// sample on posedge clk.
module main(input bit clk, input bit a);
  reg d1 = 0, d2 = 0;
  always @(posedge clk) begin
    d1 <= a;
    d2 <= d1;
  end
`ifdef REFUTED
  property follows; d1 |=> !d2; endproperty
`else
  property follows; d1 |=> d2; endproperty
`endif
  p: assert property (follows);
endmodule
