module main(input wire clk, input wire [3:0] a);
  function automatic [3:0] split(input [3:0] v, output [3:0] out);
    out = ~v;
    return v;
  endfunction
  logic [3:0] x, y;
  always_comb y = split(a,x);
  p: assert property (@(posedge clk) y == a && x == ~a);
endmodule
