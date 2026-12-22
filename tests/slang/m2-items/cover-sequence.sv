module main(input bit clk, x);
  restrict property (@(posedge clk) x |=> !x);
  check_rule: assert property (@(posedge clk) x |=> !x);
  possible: cover sequence (@(posedge clk) x ##1 !x);
  impossible: cover sequence (@(posedge clk) x ##1 x);
  too_short: cover sequence (@(posedge clk) x ##5 !x);
  wrong: assert property (@(posedge clk) !x);
endmodule
