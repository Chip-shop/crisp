module main(input wire clk, x);
  restrict property (@(posedge clk) x);
  check_x: assert property (@(posedge clk) x);
endmodule
