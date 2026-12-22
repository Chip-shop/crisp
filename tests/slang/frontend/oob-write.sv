module main(input bit clk, input logic [2:0] a);
  logic [2:0] t;
  always_ff @(posedge clk) begin t <= a; t[3] <= 1'b1; end
  p: assert property (@(posedge clk) t[0] == t[0]);
endmodule
