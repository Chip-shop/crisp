module main(input wire clk);
  wire [3:0] w = 4'b1xz0;
  wire [3:0] copy = w;
  known: assert property (@(posedge clk) w[3] && !w[0]);
  share: assert property (@(posedge clk) w == copy);
  xlow: assert property (@(posedge clk) !w[2]);
  xhigh: assert property (@(posedge clk) w[2]);
  zlow: assert property (@(posedge clk) !w[1]);
  zhigh: assert property (@(posedge clk) w[1]);
endmodule
