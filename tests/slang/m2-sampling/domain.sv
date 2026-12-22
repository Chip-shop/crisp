module main(input bit a, b, d);
  bit q = 0;
  always @(posedge a) q <= d;
`ifdef CROSS
  p: assert property (@(posedge b) q);
`else
  bit mirror = 0;
  always @(posedge a) mirror <= d;
  p: assert property (@(posedge a) q == mirror);
`endif
endmodule
