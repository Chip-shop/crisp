module main(input bit clk, input logic [2:0] t);
  part: assert property (@(posedge clk) t[3:1] == t[2:0]);
  other: assert property (@(posedge clk) undeclared_signal);
endmodule
