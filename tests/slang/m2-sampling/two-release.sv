module main(input wire clk, rst);
  bit [2:0] age = 0;
  bit q = 0;
  bit pulse;
  always_comb pulse = age == 3'd1;
  always @(posedge clk) begin
    if (age < 3'd3) age <= age + 3'd1;
    q <= pulse;
  end
  timing: assume property (@(posedge clk) rst == (age < 3'd2));
  history: assert property (@(posedge clk) disable iff (rst) $past(pulse) == q);
  check: assert property (@(posedge clk) disable iff (rst) age != 3'd2 || $past(pulse));
  wrong: assert property (@(posedge clk) disable iff (rst) !$past(pulse));
endmodule
