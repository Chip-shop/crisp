module main(input wire clk, input bit [3:0][0:0] words, input bit d);
  reverse: assert property (@(posedge clk) words[1] == words[1][0]);
  neq: assert property (@(posedge clk) !(words[1][0] != words[1]));
  distinct: assert property (@(posedge clk) words[2] != d);
  same: assert property (@(posedge clk) d == words[2]);
endmodule
