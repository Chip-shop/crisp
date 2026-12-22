module child(input bit clk, d, output bit q);
  always @(posedge clk) q <= d;
endmodule

module main(input bit a, b, d);
  bit q;
  child u(a, d, q);
  p: assert property (@(posedge b) q);
endmodule
