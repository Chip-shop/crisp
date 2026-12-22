module main(input wire clk, input wire c, input int a);
  function automatic int f(input int v, input flag);
    int x;
    if(flag) x=v;
    return x;
  endfunction
  wire [31:0] y = f(a,c);
  p: assert property (@(posedge clk) y == (c ? a : ~a));
endmodule
