// The only clock edge is negedge clk: the option does not apply.
module main(input bit clk, input bit a);
  reg d1 = 0, d2 = 0;
  always @(negedge clk) begin
    d1 <= a;
    d2 <= d1;
  end
  property follows; d1 |=> d2; endproperty
  p: assert property (follows);
endmodule
