`ifdef UNIT
typedef enum logic [1:0] {A = 2'bx0, B = 2'b01} e_t;
`endif
module main(input bit clk, input bit d);
`ifndef UNIT
  typedef enum logic [1:0] {A = 2'bx0, B = 2'b01} e_t;
`endif
  e_t e;
  assign e = d ? A : B;
  known: assert property (@(posedge clk) e[0] == !d);
  low: assert property (@(posedge clk) !e[1]);
  high: assert property (@(posedge clk) d |-> e[1]);
endmodule
