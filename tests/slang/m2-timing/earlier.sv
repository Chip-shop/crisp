module main(input wire clk, rst);
  bit [3:0] t = 0;
  always @(posedge clk) if (t < 4'd10) t <= t + 4'd1;
  wire start = (t == 0 || t == 2);
  timing: assume property (@(posedge clk) rst == (t == 3));
  retained: assert property (@(posedge clk) disable iff (rst) start |=> t == 0);
endmodule
