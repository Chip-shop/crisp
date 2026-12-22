module main(input bit clk, input logic [7:0] m [2]);
  // a packed out-of-range read of an in-range element
  p: assert property (@(posedge clk) m[0][9:8] == 2'b00);
endmodule
