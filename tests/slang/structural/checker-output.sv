checker copy(input bit clk, d, output bit q);
  always_ff @(posedge clk) q <= d;
  rise: cover property (@(posedge clk) !d ##1 d);
  seen: cover sequence (@(posedge clk) d ##1 q);
  miss: cover sequence (@(posedge clk) d ##1 !q);
endchecker
module main(input bit clk, d);
  bit q;
  wire n;
  copy c(clk, d, q);
  copy inv(.clk, .d(!d), .q(n));
  value: assert property (@(posedge clk) 1 |=> q == $past(d) && n != $past(d));
endmodule
