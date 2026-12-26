typedef enum logic [5:0] { A=6'd9, B=6'd13, C=6'd22, D=6'd27, E=6'd36, F=6'd41, G=6'd51, H=6'd60 } e_t;
module m(input clk, input bit [5:0] s, output logic u);
  function automatic logic undef(e_t sig);
    logic d = 1'b0;
    for (int i = 0, e_t t = t.first(); i < t.num(); i += 1, t = t.next()) d |= (sig === t);
    return ~d;
  endfunction
  assign u = undef(e_t'(s));
  p: assert property (@(posedge clk) s == 9 |-> !u);
endmodule
