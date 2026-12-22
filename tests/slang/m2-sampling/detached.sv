module main(input wire clk, rst);
  generate
    default disable iff (rst);
  endgenerate
  p: assert property (@(posedge clk) !rst);
endmodule
