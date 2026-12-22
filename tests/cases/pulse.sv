module pulse(input bit clk, rst);
  bit async_q = 1, sync_q = 1;
  initial assume (!rst);
`ifdef CLOCK_DATA
  initial assume (!clk);
`endif
  always_ff @(posedge clk or posedge rst)
    if (rst) async_q <= 0;
    else async_q <= 1;
  always_ff @(posedge clk) sync_q <= !rst;
  always_comb equal_after_release: assert (rst || async_q == sync_q);
endmodule
