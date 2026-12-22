// One enum declaration elaborated twice with different values: per
// parameterized instance, or (GEN) per generate iteration. Each copy keeps
// its own values (A = P, B = P + 1), checked against the parameter itself.
`ifndef GEN
module child #(parameter int P = 1) (input bit clk, input bit d);
  typedef enum bit [3:0] {A = P, B} e_t;
  e_t e;
  assign e = d ? B : A;
  pa: assert property (@(posedge clk) d || e == P);
  pb: assert property (@(posedge clk) !d || e == P + 1);
  wrong: assert property (@(posedge clk) e == P);
endmodule
module main(input bit clk, input bit d);
  child #(.P(1)) c1(.clk(clk), .d(d));
  child #(.P(5)) c2(.clk(clk), .d(d));
endmodule
`else
module main(input bit clk, input bit d);
  for(genvar i = 0; i < 2; i++) begin : g
    typedef enum bit [3:0] {A = 1 + 4 * i, B} e_t;
    e_t e;
    assign e = d ? B : A;
    pa: assert property (@(posedge clk) d || e == 1 + 4 * i);
    pb: assert property (@(posedge clk) !d || e == 2 + 4 * i);
    wrong: assert property (@(posedge clk) e == 1 + 4 * i);
  end
endmodule
`endif
