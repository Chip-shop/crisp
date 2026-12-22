// A one-bit vector is not a scalar clock input: the option does not apply.
module main(input bit [0:0] clk, input bit a);
  reg d1 = 0, d2 = 0;
  always @(posedge clk) begin
    d1 <= a;
    d2 <= d1;
  end
  property follows; d1 |=> d2; endproperty
  p: assert property (follows);
endmodule
