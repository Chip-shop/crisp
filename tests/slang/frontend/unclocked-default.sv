// A default clocking clocks the named property.
module main(input bit clk, input bit a);
  reg d1 = 0, d2 = 0;
  always @(posedge clk) begin
    d1 <= a;
    d2 <= d1;
  end
  default clocking @(posedge clk); endclocking
  property follows; d1 |=> d2; endproperty
  p: assert property (follows);
endmodule
