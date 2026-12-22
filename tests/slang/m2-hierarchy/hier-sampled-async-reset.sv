module child(input bit clk, input bit rst, input bit d, output bit q);
  always_ff @(posedge clk or posedge rst)
    if(rst)
      q <= 1'b0;
    else
      q <= d;
endmodule

module main(input bit clk, input bit rst, input bit d);
  bit q;
  child u(.clk(clk), .rst(rst), .d(d), .q(q));
  p: assert property (@(posedge clk) q == $past(d, 1));
endmodule
