// prim_assert.sv delays an initial check. The cycle model has no time, so the
// check applies in every state.
module main(input clk, input a);
  parameter int W = 4;
  bit r = 0;
  always_ff @(posedge clk) r <= 1;
  initial begin
    #1ps;
    width: assert (W == 4);
  end
  initial begin #0; #1; begin wrong_const: assert (W == 5) else $error("W"); end end
  initial #2 wrong_late: assert (!r);
endmodule
