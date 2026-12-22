module main(input bit clk, input logic [3:0] x, input logic [1:0] n);
  logic [3:0] y;
  assign y = x ** n;
  dynamic: assert property (@(posedge clk)
    $isunknown({x,n}) ? y === 'x :
    y == (n == 0 ? 4'd1 : n == 1 ? x : n == 2 ? x*x : x*x*x));
  fixed: assert property (@(posedge clk)
    (x ** 3) === (x*x*x) && (x ** 0) === ($isunknown(x) ? 4'bx : 4'd1));
  negative: assert property (@(posedge clk) ($signed(x) ** -1) === (4'sd1 / $signed(x)));
  special: assert property (@(posedge clk)
    (0**0) == 1 && (1**2'bx) === 'x && (4'bz**0) === 'x &&
    (4'b0**-1) === 'x);
endmodule
