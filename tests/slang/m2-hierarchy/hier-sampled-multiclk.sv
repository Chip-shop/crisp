module child(input bit clk2, input bit d, output bit q);
  always_ff @(posedge clk2) q <= d;
endmodule

module main(input bit clk, input bit clk2, input bit d);
  bit q;
  child u(.clk2(clk2), .d(d), .q(q));
  p: assert property (@(posedge clk) q == $past(d, 1));
endmodule
