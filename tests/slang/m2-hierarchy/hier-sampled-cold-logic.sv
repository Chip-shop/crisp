module child(input bit clk, input bit d, output bit q);
  always_ff @(posedge clk) q <= d;
endmodule

module main(input bit clk, input logic top_l);
  bit q;
  child u(.clk(clk), .d(top_l), .q(q));
  p: assert property (@(posedge clk)
    always ((!$past(top_l, 1) && top_l) implies top_l));
endmodule
