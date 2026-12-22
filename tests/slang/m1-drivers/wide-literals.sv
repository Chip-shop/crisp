module main(input wire clk);
  wire [39:0] x = 'bx;
  tri1 [39:0] released = 'bz;
  tri1 [39:0] sized = 32'bz;
  high_z: assert property (@(posedge clk) released[39]);
  sized_z: assert property (@(posedge clk) !sized[39] && sized[31]);
  high_x: assert property (@(posedge clk) x[39]);
  low_x: assert property (@(posedge clk) !x[39]);
endmodule
