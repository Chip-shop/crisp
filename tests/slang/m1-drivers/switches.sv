module main(input wire clk, input wire en,d);
  tri1 buf_out;
  tri0 inv_out;
  bufif1 (buf_out, d, en);
  notif0 (inv_out, d, en);
  on: assert property (@(posedge clk) !en || (buf_out == d && !inv_out));
  off: assert property (@(posedge clk) en || (buf_out && inv_out == !d));
endmodule
