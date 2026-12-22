// Reset timing under the cycle-based transition model shared by both routes.
// HELD: the reset is high at every step, so the reset branch is taken.
// PULSE: the reset is low at every modeled sample, so r stays 1. (A pulse
// that begins and ends between two transitions is in neither route's model.)
module main(input clk, rst, output reg r);
  initial r = 1'b1;
  always_ff @(posedge clk or posedge rst) if (rst) r <= 1'b0; else r <= 1'b1;
`ifdef HELD
  env: assume property(@(posedge clk) rst);
`else
  env: assume property(@(posedge clk) !rst);
`endif
  one: assert property(@(posedge clk) r == 1'b1);
endmodule
