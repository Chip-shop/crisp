// Explicit enumerator values: sized, an implicit increment after an explicit
// value, a constant expression, and a signed base, declared at module scope
// or (UNIT) in the compilation unit. Each property depends on the encoding.
`ifdef UNIT
typedef enum logic [3:0] {IDLE = 4'h1, BUSY = 4'h7, NEXT, LAST = 2 + 9} op_t;
typedef enum int {NEG = -3, POS = 5} s_t;
`endif
module main(input bit clk, input bit [1:0] d);
`ifndef UNIT
  typedef enum logic [3:0] {IDLE = 4'h1, BUSY = 4'h7, NEXT, LAST = 2 + 9} op_t;
  typedef enum int {NEG = -3, POS = 5} s_t;
`endif
  op_t op;
  s_t s;
  assign op = d == 2'd0 ? IDLE : d == 2'd1 ? BUSY : d == 2'd2 ? NEXT : LAST;
  assign s = d[0] ? NEG : POS;
  encoding: assert property (@(posedge clk)
    (op == 4'h1) == (d == 2'd0) && (op == 4'h7) == (d == 2'd1) &&
    (op == 4'h8) == (d == 2'd2) && (op == 4'hb) == (d == 2'd3));
  sign: assert property (@(posedge clk) (s == NEG) == (s == -3) && (s == POS) == (s == 5));
  wrong: assert property (@(posedge clk) op != NEXT);
endmodule
