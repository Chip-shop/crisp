// Integer-atom enumeration bases: the declared base sets the width and
// signedness of the values (IEEE 1800-2017 6.19).
module main(input bit clk);
`ifdef INTEGER
  typedef enum integer {N = -1, P = 1} t;
  t v;
  assign v = N;
  neg: assert property (@(posedge clk) v < 0);
  pos: assert property (@(posedge clk) v > 0);
`else
  typedef enum int unsigned {X = 32'hFFFFFFFF, Y = 5} t;
  t v;
  assign v = X;
  // True only under the unsigned reading of the base.
  pos: assert property (@(posedge clk) v > 0);
  // True only under a signed reading of the base.
  neg: assert property (@(posedge clk) v < 0);
`endif
endmodule
