// A compilation-unit alias of a logic vector stays four-state: a committed X
// is not a known zero. Its bit twin (BIT) is two-state.
`ifdef BIT
typedef bit [3:0] v_t;
`else
typedef logic [3:0] v_t;
`endif
module main(input bit clk);
  v_t r = 4'b0000;
  always @(posedge clk) r <= 4'bxxxx;
  zero: assert property (@(posedge clk) r == 4'b0000);
endmodule
