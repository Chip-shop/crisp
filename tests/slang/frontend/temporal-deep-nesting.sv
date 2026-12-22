module main(input bit clk, a, b);
  deep: assert property (@(posedge clk) a ##4000 b |=> a ##4000 b |=> b);
  keep: assert property (@(posedge clk) a || !a);
endmodule
