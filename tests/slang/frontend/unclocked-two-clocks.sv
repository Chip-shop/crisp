// Two clocks: native reads the unclocked property once per transition.
module main(input bit clk1, input bit clk2, input bit a);
  reg d1 = 0, d2 = 0;
  always @(posedge clk1) d1 <= a;
  always @(posedge clk2) d2 <= d1;
  property follows; d1 |=> d2; endproperty
  p: assert property (follows);
endmodule
