module main(input bit clk, input logic [3:0] a);
  logic [2:0] t;
  logic x;
  always_ff @(posedge clk) {t[3:1], x} <= a;
  p: assert property (@(posedge clk) x == x);
endmodule
