module main(input bit clk, input logic [2:0] a, input logic [2:0] t);
  logic [2:0] r;
  always_ff @(posedge clk) begin r <= a; r[3] <= 1'b1; end
  p: assert property (@(posedge clk) t[3:1] == t[2:0]);
endmodule
