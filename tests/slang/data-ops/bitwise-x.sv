module main(input bit clk, input logic [3:0] d);
  wire [3:0] a = d & 4'b1x0z;
  wire [3:0] b = d | 4'b0z1x;
  bit [3:0] c;
  always_comb c = d ^ 4'b1xz0;
  masked: assert property (@(posedge clk) (a & ~d) == 0 && (b | d) == b);
  known: assert property (@(posedge clk) !a[1] && b[1] && a[3] == d[3]);
  coerced: assert property (@(posedge clk) c == {~d[3], 2'b00, d[0]});
  free: assert property (@(posedge clk) !a[2]);
  other: assert property (@(posedge clk) a[2] == d[2]);
endmodule
