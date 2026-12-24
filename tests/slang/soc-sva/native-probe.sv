// The widened select alone would send this design with an unsupported property
// to native EBMC, which cannot elaborate it. The other verdicts stay.
module child(input clk, rst, input [3:0] a, input [1:0] i);
  wire w = a[i];
  logic en;
  always_ff @(posedge clk) en <= a[0];
  int s [2];
  int t [2];
  assign s = '{32'(a), 1};
  assign t = a[0] ? s : '{0, 0};
  sel: assert property (@(posedge clk) w == a[i]);
  arr: assert property (@(posedge clk) t[0] == (a[0] ? 32'(a) : 0));
  state: assert property (@(posedge clk) disable iff (en) 1);
  wrong: assert property (@(posedge clk) t[1] == 0);
endmodule
module main(input clk, rst, input [3:0] a, input [1:0] i); child c(.*); endmodule
