module main(input bit clk, input logic [2:0] t);
  // Constant reads outside [2:0]; the missing bits read as x.
  part: assert property (@(posedge clk) t[3:1] == t[2:0]);
  bit_select: assert property (@(posedge clk) t[3] == 1'b0);
endmodule
