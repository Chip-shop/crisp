primitive mux(out, sel, a, b);
  output out;
  input sel, a, b;
  table
    0 0 ? : 0;
    0 1 ? : 1;
    1 ? 0 : 0;
    1 ? 1 : 1;
  endtable
endprimitive

module main(input bit clk, sel, a, b);
  wire y;
  mux u(y, sel, a, b);
  exact: assert property (@(posedge clk) y == (sel ? b : a));
  wrong: assert property (@(posedge clk) y == a);
endmodule
