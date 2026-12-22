module main(input wire clk, rst);
  default clocking cb @(posedge clk); endclocking
  default disable iff (rst);
  inherited: assert property (!rst);
  overridden: assert property (disable iff (1'b0) !rst);
  explicit: assert property (@(posedge clk) disable iff (rst) !rst);
endmodule
