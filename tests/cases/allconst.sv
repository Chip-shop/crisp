module allconst_binder(
`ifdef FIRST
  (* allconst *) input logic [3:0] b,
`endif
  input logic clk, input logic [3:0] x
`ifdef LATER
  , (* allconst *) input logic [3:0] b
`endif
);
`ifdef NET
  // Yosys reads (* allconst *) as "for all b": the assumption forces x == 15.
  (* allconst *) wire [3:0] b;
`endif
  a_requires: assume property (@(posedge clk) x >= b);
  p_max: assert property (@(posedge clk) x == 4'd15);
endmodule
