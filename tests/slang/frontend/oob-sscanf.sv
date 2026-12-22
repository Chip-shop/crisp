module main(input bit clk);
  logic [2:0] r;
  initial void'($sscanf("1", "%b", r[3:2]));
  p: assert property (@(posedge clk) r[0] == r[0]);
endmodule
