module main(input bit clk, rst);
  bit q = 1'b1;
  bit first = 1'b1;
  always_ff @(posedge clk) first <= 0;
  always_ff @(posedge clk or posedge rst)
    if (rst) q <= 0; else q <= 1;
  pulse: assume property (@(posedge clk) rst |=> !rst);
  now: assert property (@(posedge clk) rst |-> !q);
  bad: assert property (@(posedge clk) rst |-> q);
  history: assert property (@(posedge clk) rst ##1 !rst |-> !$past(q) && !q);
  cold: assert property (@(posedge clk) first && rst |-> $past(q) && !q);
endmodule
