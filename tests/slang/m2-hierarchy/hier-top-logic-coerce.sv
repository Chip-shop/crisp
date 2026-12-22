module child(input bit clk);
endmodule

module main(input wire clk, input wire a);
  child c(.clk(clk));
  assign a = 1'b0;
  p: assert property (@(posedge clk) a |=> a);
endmodule
