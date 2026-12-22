module main(input bit clk, input logic [7:0] m [2]);
  // an out-of-range element of the unpacked array
  p: assert property (@(posedge clk) m[2] == 8'h00);
endmodule
