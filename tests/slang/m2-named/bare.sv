module main(input wire clk, a);
  property means_a; a; endproperty
  property unused; !a; endproperty
  bare: assert property (@(posedge clk) means_a);
  called: assert property (@(posedge clk) means_a());
  control: assert property (@(posedge clk) a);
endmodule
