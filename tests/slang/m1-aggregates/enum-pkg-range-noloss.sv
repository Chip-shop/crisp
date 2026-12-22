package p;
  parameter int W = 6;
endpackage

typedef enum logic [p::W-1:0] {
  UA = 6'h00,
  UB = 6'h01
} u_op_t;

module main(input bit clk, input bit d);
  u_op_t u;
  assign u = d ? UB : UA;
  p_enum: assert property (@(posedge clk) d ? (u == UB) : (u == UA));
  // Unlabeled cover is unsupported in slang; relaxed must still fall back whole to native.
  cover property (@(posedge clk) u == UB);
endmodule
