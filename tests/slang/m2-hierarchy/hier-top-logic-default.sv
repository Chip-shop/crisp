module child(input bit clk);
endmodule

module main(input logic clk, input logic a = 1'b0);
  child c(.clk(clk));
  p: assert property (@(posedge clk) a |=> a);
endmodule
