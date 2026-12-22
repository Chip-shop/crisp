module main(input bit clk, input bit [3:0] a);
  timeunit 1ns;
  timeprecision 1ps;
  localparam int N = int'(10.0 / 2.5);
  localparam int M = (2:7:11);
  localparam int T = int'(3500ps);
  int i;
  bit low;
  always_comb i = (0 : a : 12);
  always_comb low = 3.5;
  param_ok: assert property (@(posedge clk) N == 4 && M == 7 && T == 4);
  typ_ok: assert property (@(posedge clk) i == a);
  cast_ok: assert property (@(posedge clk) int'(3.6) == 4 && int'(-3.5) == -4 && !low);
  time_ok: assert property (@(posedge clk) int'(2400ps) == 2);
  trunc_ok: assert property (@(posedge clk) $rtoi(3.9) == 3);
endmodule
