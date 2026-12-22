module main(input wire clk, input int a);
  function automatic int f(int a);
    int x;
    x = a;
    return x;
  endfunction
  wire [31:0] first = f(a);
  wire [31:0] second = f(~a);
  identity: assert property (@(posedge clk) first == a);
  independent: assert property (@(posedge clk) second == ~a);
  distinct: assert property (@(posedge clk) first != second);
endmodule
