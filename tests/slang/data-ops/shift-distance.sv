// The distance of a shift is unsigned (IEEE 1800-2017 11.4.10): 2'sb10 is 2.
module shr #(parameter signed [2:0] P = 3'sd4)
  (input signed [1:0] s, input [7:0] a, output [7:0] y, z);
  assign y = a >> s;
  assign z = a >> P;
endmodule
module main(input clk, input [7:0] a, input signed [7:0] b);
  localparam signed [1:0] S = -2;
  localparam [7:0] FOLDED = 8'd64 >> S;
  wire [7:0] y, z;
  shr u(.s(S), .a(a), .y(y), .z(z));
  wire signed [7:0] r = b >>> S;
  reg [7:0] c;
  always @* begin c = a; c = c << S; end
  left: assert property (@(posedge clk) c == {a[5:0], 2'b00});
  port: assert property (@(posedge clk) y == {2'b00, a[7:2]});
  param: assert property (@(posedge clk) z == {4'b0000, a[7:4]});
  arith: assert property (@(posedge clk) r == {{2{b[7]}}, b[7:2]});
  folded: assert property (@(posedge clk) FOLDED == 16);
  keep_left: assert property (@(posedge clk) c == a);
  keep_port: assert property (@(posedge clk) y == a);
  keep_param: assert property (@(posedge clk) z == a);
  keep_arith: assert property (@(posedge clk) r == b);
endmodule
