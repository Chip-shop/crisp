// Compilation-unit typedefs: a non-aggregate alias, a signed alias, an enum
// with explicit values on a 4-state vector base, and an unpacked struct of
// logic fields. Each property depends on the alias's width, sign or encoding.
typedef logic [7:0] byte_t;
typedef bit signed [3:0] s4_t;
typedef enum logic [3:0] {IDLE = 4'h1, BUSY = 4'h7} op_t;
typedef struct { logic en; logic [1:0] sel; } info_t;
module main(input bit clk, input bit [7:0] d);
  byte_t b;
  s4_t s;
  op_t op;
  info_t i;
  assign b = d;
  assign s = -4'sd3;
  assign op = d[0] ? BUSY : IDLE;
  assign i.en = d[1];
  assign i.sel = d[3:2];
  width: assert property (@(posedge clk) b + 8'd1 == d + 8'd1);
  sign: assert property (@(posedge clk) s < 0);
  encoding: assert property (@(posedge clk) op == 4'h7 || op == 4'h1);
  wrong: assert property (@(posedge clk) op == IDLE);
  layout: assert property (@(posedge clk) i.sel == d[3:2]);
endmodule
