// A widened declaration next to a property slang cannot lower: the whole design
// still falls back to native, as before the declaration was lowered, so no
// native verdict is lost. Default: a module enum with sized initializers;
// UNIT: a compilation-unit typedef; PLAIN: an enum that was always lowered
// (unsized initializers) keeps its property-local gap.
`ifdef UNIT
typedef logic [1:0] pair_t;
`endif
module child(input bit clk, input logic a, output logic q);
  always_ff @(posedge clk) q <= a;
endmodule
module main(input bit clk, input logic a);
`ifdef PLAIN
  typedef enum logic [3:0] {IDLE = 1, BUSY = 7} op_t;
`elsif UNIT
`else
  typedef enum logic [3:0] {IDLE = 4'h1, BUSY = 4'h7} op_t;
`endif
  logic q;
  child c(.clk(clk), .a(a), .q(q));
`ifdef ASSUME
  env: assume property (@(posedge clk) a |=> q);
  p: assert property (@(posedge clk) 1'b1);
`else
  p: assert property (@(posedge clk) a |=> q);
`endif
  ok: assert property (@(posedge clk) a == a);
endmodule
