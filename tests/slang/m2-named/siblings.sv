module leaf(input wire clk, input bit d);
  property holds; d; endproperty
  check: assert property (@(posedge clk) holds);
endmodule
module main(input wire clk);
  leaf left(clk,1'b1), right(clk,1'b0);
  keep: assert property (@(posedge clk) 1'b1);
endmodule
