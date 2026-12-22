module child(p, o);
  typedef struct packed { logic [3:0] lo; logic [3:0] hi; } pair_s;
  typedef pair_s [1:0] arr_t;
  input arr_t p;
  output logic o;
  assign o = p[0].lo[0];
endmodule

module main(input bit clk, input logic [15:0] x, output logic y);
  child u(.p(x), .o(y));
  p: assert property (@(posedge clk) y == y);
endmodule
