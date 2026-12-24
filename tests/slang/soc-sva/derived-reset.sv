// A reset computed from top-level inputs alone changes only with them. One
// register bit changes once after a clock edge. A clock passed through a
// buffer cell is the same clock.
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
`elsif TWO_BITS
  logic s, t;
  always_ff @(posedge clk) begin s <= d; t <= s; end
  assign rst = !(rst_n && !(s && t));
`elsif TWO_PATHS
  logic s, n;
  always_ff @(posedge clk) s <= d;
  assign n = !s;
  assign rst = !(s || n);
`elsif SHARED
  logic s;
  always_ff @(posedge clk or negedge rst_n) if(!rst_n) s <= 0; else s <= d;
  assign rst = rst_n ^ s;
`elsif SELF
  assign rst = !(rst_n && q);
`else
  assign rst = !(test ? test_rst_n : rst_n);
`endif
  always_ff @(posedge gclk or posedge rst)
    if(rst) q <= 1; else q <= d;
  assert_reset: assert property (@(posedge clk) rst |-> q);
  data: assert property (@(posedge clk) !rst ##1 !rst |-> q == $past(d));
  wrong_next: assert property (@(posedge clk) rst |-> !q);
  wrong: assert property (@(posedge clk) !rst_n |-> q);
endmodule
module main(input clk, rst_n, test_rst_n, test, d, output logic q);
  child c(.*);
endmodule
