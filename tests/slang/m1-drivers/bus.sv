module main(input wire clk, input wire ea, eb, a, b, d);
  tri y;
  assign y = ea ? a : 1'bz;
  assign y = eb ? b : 1'bz;
  left: assert property (@(posedge clk) !ea || eb || y == a);
  right: assert property (@(posedge clk) ea || !eb || y == b);
  agree: assert property (@(posedge clk) !ea || !eb || a != b || y == a);
  conflict0: assert property (@(posedge clk) !ea || !eb || a == b || y);
  conflict1: assert property (@(posedge clk) !ea || !eb || a == b || !y);
  shared: assert property (@(posedge clk) (y ^ y) == 0);
  independent: assert property (@(posedge clk) (y ^ d) == 0);
endmodule
