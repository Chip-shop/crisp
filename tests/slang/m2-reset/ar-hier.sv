// The child property remains unsupported locally.
module child(input clk, rst, a, output reg b);
  always_ff @(posedge clk or posedge rst) if (rst) b <= 0; else b <= a;
  p: assert property(@(posedge clk) b |-> a);
endmodule
module main(input clk, rst, a);
  wire b;
  child c(.clk(clk), .rst(rst), .a(a), .b(b));
endmodule
