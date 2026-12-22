checker unused_chk; endchecker
module main(input bit clk1, clk2, a, b);
  logic r1, r2;
  always @(posedge clk1) r1 <= a;
  always @(posedge clk2) r2 <= b;
  p: assert property (@(posedge clk1) always[0:19] always[0:19] (r1 == r2));
endmodule
