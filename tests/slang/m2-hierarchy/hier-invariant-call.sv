// An invariant may call a pure function, as a Boolean over the current state.
module child(input logic [3:0] a, output logic [3:0] y);
  assign y = a ^ 4'd5;
endmodule

module main(input logic clk, input logic [3:0] a);
  logic [3:0] y;
  child u(.a, .y);

  function automatic logic is_not(logic [3:0] v, n);
    return v != n;
  endfunction
  int calls = 0;
  function automatic logic counted(logic [3:0] v);
    calls++;
    return v != 4'd9;
  endfunction

  p_good: assert property (@(posedge clk) always is_not(y, a));
  p_guarded: assert property (@(posedge clk) always
    is_not(a, 4'd9) |-> is_not(y, 4'd12));
  p_wrong: assert property (@(posedge clk) always is_not(y, 4'd9));
`ifdef IMPURE
  p_impure: assert property (@(posedge clk) always counted(y));
`endif
`ifdef SAMPLED
  p_sampled: assert property (@(posedge clk) always is_not($past(y), 4'd9));
`endif
endmodule
