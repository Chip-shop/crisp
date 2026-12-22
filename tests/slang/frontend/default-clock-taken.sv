// The injected clocking name is taken: the second compilation has a new
// error, so the original design falls back as without the option.
module main(input bit clk, input bit a);
  wire __ebmc_slang_default_clock = a;
  reg d1 = 0, d2 = 0;
  always @(posedge clk) begin
    d1 <= a;
    d2 <= d1;
  end
  property follows; d1 |=> d2; endproperty
  p: assert property (follows);
endmodule
