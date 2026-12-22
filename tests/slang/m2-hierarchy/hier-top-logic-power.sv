module child(input bit clk);
endmodule

module main(input logic clk, input logic [3:0] a);
  child c(.clk(clk));
  p: assert property (@(posedge clk) 1'b1 |=> (a ** 2) == (a ** 2));
endmodule
