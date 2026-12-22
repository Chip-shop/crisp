// clk used as data in the property body; compared with the native frontend.
module main(input bit clk, input bit x);
  reg d = 0;
  always @(posedge clk) d <= x;
  p: assert property (clk |-> x);
endmodule
