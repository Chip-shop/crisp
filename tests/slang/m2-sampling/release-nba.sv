module main(input wire clk);
  bit rst = 1;
  always @(posedge clk) rst <= 0;
  high: assert property (@(posedge clk) disable iff (rst) rst);
  low: assert property (@(posedge clk) disable iff (rst) !rst);
endmodule
