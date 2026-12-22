// An asynchronous reset is a second event: the option does not apply.
module main(input bit clk, input bit rst, input bit a);
  reg d1 = 0, d2 = 0;
  always @(posedge clk or posedge rst)
    if(rst) begin d1 <= 0; d2 <= 0; end
    else begin d1 <= a; d2 <= d1; end
  property follows; !rst && d1 |=> d2 || rst; endproperty
  p: assert property (follows);
endmodule
