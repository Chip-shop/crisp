// An enumerator with an X bit on a four-state base keeps a gap.
`ifdef UNIT
typedef enum logic [1:0] {A = 2'bx0, B = 2'b01} e_t;
`endif
module main(input bit clk, input bit d);
`ifndef UNIT
  typedef enum logic [1:0] {A = 2'bx0, B = 2'b01} e_t;
`endif
  e_t e;
  assign e = d ? A : B;
  p: assert property (@(posedge clk) e != A);
endmodule
