module child #(parameter int N = 1)
  (input logic clk, rst, a, input logic [1:0] d, input logic idx);
  logic q;
  always_ff @(posedge clk) q <= a;
  if (N == 1) begin : gen
    wire g = q && d[idx];
    nested: assert property (@(posedge clk) disable iff (rst)
      g |-> q |-> d[idx]);
    repeated: assert property (@(posedge clk) disable iff (rst)
      g [*(N+1)] |-> q);
    wrong: assert property (@(posedge clk) disable iff (rst)
      g |-> q |-> !d[idx]);
  end
endmodule
module main(input logic clk, rst, a, input logic [1:0] d, input logic idx);
  child c(.clk(clk), .rst(rst), .a(a), .d(d), .idx(idx));
endmodule
