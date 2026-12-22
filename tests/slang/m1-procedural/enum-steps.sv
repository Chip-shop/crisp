module main(input bit clk, input bit [2:0] d);
  typedef enum logic [2:0] {A = 1, B = 5, C = 2} state_t;
  function automatic logic valid(logic [2:0] v);
    logic seen = 0;
    for (int i = 0, state_t t = t.first(); i < t.num(); i += 1, t = t.next())
      seen |= (v === t);
    return seen;
  endfunction
  wire ok = valid(d);
  complete: assert property (@(posedge clk) ok == (d == 1 || d == 5 || d == 2));
  wrong: assert property (@(posedge clk) ok == (d == 1));
endmodule
