module stage #(parameter WIDTH = 1)
  (input wire clk, rst, input wire [WIDTH-1:0] d, output wire [WIDTH-1:0] q);
  reg first = 1'b1;
  always @(posedge clk) first <= 1'b0;
  assign q = d;

  connected: assert property (@(posedge clk) q == d);
  assert property (@(posedge clk) rst == first);
endmodule

module direct #(parameter W = 2)(input wire [W-1:0] d, output wire [W-1:0] q);
  assign q = d;
endmodule

module forwarded #(parameter N = 2)
  (input wire clk, input wire [N-1:0] a, b, output wire [N-1:0] x, y);
  direct #(.W(N)) u(.q(x), .d(a)), v(.d(b), .q(y));
  p: assert property (@(posedge clk) x == a && y == b);
endmodule

module via_expression #(parameter N = 1)
  (input wire clk, input wire [N:0] d, output wire [N:0] q);
  direct #(N+1) u(d, q);
  p: assert property (@(posedge clk) q == d);
endmodule

module main(input wire clk, rst_a, rst_b, input wire [1:0] a, input wire [3:0] b,
            output wire [1:0] x, output wire [3:0] y);
  stage #(.WIDTH(2)) left(.d(a), .q(x), .clk(clk), .rst(rst_a));
  stage #(4) right(clk, rst_b, b, y);
  same: assert property (@(posedge clk) left.q == x && right.q == y);
endmodule
