// Two modules (the child has no clocked process): v1 covers single-module
// designs only, so the design falls back as without the option.
module inv(input bit i, output bit o);
  assign o = !i;
endmodule
module main(input bit clk, input bit a);
  bit b;
  inv u(.i(a), .o(b));
  reg d1 = 0, d2 = 0;
  always @(posedge clk) begin
    d1 <= b;
    d2 <= d1;
  end
  property follows; d1 |=> d2; endproperty
  p: assert property (follows);
endmodule
