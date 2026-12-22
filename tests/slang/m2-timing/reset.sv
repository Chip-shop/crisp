module main(input wire clk, rst);
  bit [3:0] t = 0;
  always @(posedge clk) if (t < 4'd10) t <= t + 4'd1;
  wire start = t == 4'd1;
  wire hit = t == 4'd2;
  wire late = t == 4'd4;
  wire another = t == 4'd6;
  timing: assume property (@(posedge clk) rst == (t == `RESET_FRAME));
  overlap: assert property (@(posedge clk) disable iff (rst) start ##1 hit |-> late);
  next: assert property (@(posedge clk) disable iff (rst) start ##1 hit |=> late);
  new_attempt: assert property (@(posedge clk) disable iff (rst) another |=> start);
endmodule
