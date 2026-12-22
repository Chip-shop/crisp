module high(inout supply1 s);
endmodule
module taps(inout supply0 lo, inout supply1 hi, inout wand folded);
  assign lo = 1'b1;
  assign hi = 1'bx;
  assign folded = 1'b0;
endmodule
module main(input wire ext);
  wire opposite, raised, low;
  high up(opposite);
  taps u(opposite, raised, low);
  assign raised = 1'b0;
  assign low = 1'bx;
  wire directional = raised;
  assign directional = 1'b0;
  supply0 ground;
  assign ground = 1'b1;
  assign ext = 1'b0;
  always_comb begin
    supplies: assert ({opposite, raised, low, directional, ground} === 5'bx10x0);
    external: assert (ext === 1'b0 || ext === 1'bx);
    conflict: assert (ext === 1'b0);
  end
endmodule
