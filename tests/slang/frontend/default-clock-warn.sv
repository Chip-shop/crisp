// An injectable design with a slang parse warning (empty if body): the warning
// is printed as without the option.
module main(input bit clk, input bit a);
  bit d1 = 0, d2 = 0;
  always @(posedge clk) begin
    d1 <= a;
    d2 <= d1;
    if (a);
  end
  p: assert property (d1 |=> d2);
endmodule
