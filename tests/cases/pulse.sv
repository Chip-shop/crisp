module pulse(input bit clk, rst);
  bit async_q = 1, sync_q = 1;
  initial assume (!clk && !rst);
  always_ff @(posedge clk or posedge rst)
    if (rst) async_q <= 0;
    else async_q <= 1;
  always_ff @(posedge clk) sync_q <= !rst;
  always_comb equal_after_release: assert (rst || async_q == sync_q);
endmodule
