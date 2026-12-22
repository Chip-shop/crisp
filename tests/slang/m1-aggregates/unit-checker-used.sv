checker used_chk(input logic clk, input logic [31:0] data);
  assert property (@(posedge clk) data != 10);
endchecker
module main(input clk);
  reg [31:0] counter = 0;
  always_ff @(posedge clk) counter++;
  used_chk c(clk, counter);
endmodule
