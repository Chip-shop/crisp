// A compilation-unit alias of an alias keeps the target's direction and
// four-state tag: q[7] is the LSB; a committed X is not zero.
`ifdef BIT
typedef bit [4:7] a_t;
`else
typedef logic [4:7] a_t;
`endif
typedef a_t b_t;
module main(input bit clk);
  b_t q;
  b_t r = 4'b0000;
  assign q = 4'b0001;
  always @(posedge clk) r <= 4'bxxxx;
  lsb: assert property (@(posedge clk) q[7] == 1'b1);
  zero: assert property (@(posedge clk) r == 4'b0000);
endmodule
