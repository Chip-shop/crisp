module main(input bit choose, input bit [3:0] d, output bit [1:0] q);
  assign q = d[choose ? 2'bx : 2'd1 +: 2];
endmodule
