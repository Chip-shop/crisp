// A compilation-unit alias of a scalar logic stays four-state: a committed X is
// not a known zero. Its bit twin (BIT) is two-state.
`ifdef BIT
typedef bit flag_t;
`else
typedef logic flag_t;
`endif
module main(input bit clk);
  flag_t f = 1'b0;
  always @(posedge clk) f <= 1'bx;
  zero: assert property (@(posedge clk) f == 1'b0);
endmodule
