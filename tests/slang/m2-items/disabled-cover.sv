module main(input bit clk, rst);
  default disable iff (rst);
  blocked: cover property (@(posedge clk) rst);
  blocked_seq: cover sequence (@(posedge clk) disable iff (rst) rst);
  mid: cover sequence (@(posedge clk) !rst ##1 rst ##1 !rst);
  mid_p: cover property (@(posedge clk) disable iff (rst) !rst ##1 rst ##1 !rst);
  live: cover property (@(posedge clk) disable iff (rst) !rst);
  live_seq: cover sequence (@(posedge clk) !rst ##1 !rst);
  override: cover sequence (@(posedge clk) disable iff (0) rst);
  pending: cover property (@(posedge clk) !rst ##8 !rst);
endmodule
