// The registers sample an internal net: the option names no top input.
module main(input bit clk, input bit a);
  wire c = clk;
  reg d1 = 0, d2 = 0;
  always @(posedge c) begin
    d1 <= a;
    d2 <= d1;
  end
  property follows; d1 |=> d2; endproperty
  p: assert property (follows);
endmodule
