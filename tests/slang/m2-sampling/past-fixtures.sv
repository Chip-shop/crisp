// $past of four-state operands at a frame >= 0: an anyseq net, a dynamic memory index, a
// two-dimensional array, and a variable used before its declaration (1800-2017 6.21), which
// only the non-strict slang front end accepts.
module main(input clk, input [1:0] addr, input data, input [3:0] x, a);
  (* anyseq *) wire [3:0] b;
  any: assert property (@(posedge clk) ##1 b == $past(b));
  bit flag [0:3];
  always @(posedge clk) flag[addr] <= data;
  written: assert property (@(posedge clk) 1 |=> flag[$past(addr)] == $past(data));
  reg [3:0] slot [0:1][0:1];
  always @(posedge clk) slot[0][1] <= x;
  kept: assert property (@(posedge clk) 1 |=> slot[0][1] == $past(x));
  always_ff @(posedge clk) q <= a;
  logic [3:0] q;
  follows: assert property (@(posedge clk) 1 |=> q == $past(a));
endmodule
