// An injectable design with an unrelated unsupported property and a slang
// parse warning (empty if body): the injected run has a property gap, so the
// whole design takes today's AssertionNoClock fallback and native decides.
module main(input bit clk, input bit a);
  bit d1 = 0, d2 = 0;
  always @(posedge clk) begin
    d1 <= a;
    d2 <= d1;
    if (a);
  end
  p: assert property (d1 |=> d2);
  inexact: assert property (disable iff (a) d1 |-> d2 ##1 1'b1);
endmodule
