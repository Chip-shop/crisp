// A reset computed from top-level inputs alone changes only with them, and a
// clock passed through a buffer cell is the same clock.
module buffer(input i, output o);
  assign o = i;
endmodule
module child(input clk, rst_n, test_rst_n, test, d, output logic q);
  logic rst, gclk;
  buffer b(.i(clk), .o(gclk));
`ifdef CLOCK_CONE
  assign rst = !rst_n || clk;
`elsif STATE
  logic s;
  always_ff @(posedge clk) s <= d;
  assign rst = !rst_n || s;
`else
  assign rst = !(test ? test_rst_n : rst_n);
`endif
  always_ff @(posedge gclk or posedge rst)
    if(rst) q <= 1; else q <= d;
  assert_reset: assert property (@(posedge clk) rst |-> q);
  data: assert property (@(posedge clk) !rst ##1 !rst |-> q == $past(d));
  wrong: assert property (@(posedge clk) !rst_n |-> q);
endmodule
module main(input clk, rst_n, test_rst_n, test, d, output logic q);
  child c(.*);
endmodule
