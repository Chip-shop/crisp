module main(input wire clk, input bit sel, input bit [0:1][3:0] a,b);
  wire [7:0] x = a, y = b;
  wire [0:1][3:0] z = sel ? a + b : a;
  wire [7:0] result = sel ? x + y : x;
  wire [0:1][3:0] mixed = (a ^ b) << 1;
  wire [7:0] flat = mixed;
  wire low = a;
  first: assert property (@(posedge clk) z[0] == result[7:4]);
  second: assert property (@(posedge clk) z[1] == result[3:0]);
  shift: assert property (@(posedge clk) flat == ((x ^ y) << 1));
  less: assert property (@(posedge clk) (a < b) == (x < y));
  truncate: assert property (@(posedge clk) low == x[0]);
  nonzero: assert property (@(posedge clk) x != 8'hF0 || x);
endmodule
