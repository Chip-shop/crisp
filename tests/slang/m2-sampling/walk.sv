module main(input wire clk);
  bit [2:0] tick = 0;
  always @(posedge clk) if (tick < 3'd5) tick <= tick + 3'd1;
  bit [1:0] d;
  always_comb d = tick == 3'd0 ? 2'd0 : tick < 3'd3 ? 2'd2 : tick == 3'd3 ? 2'd3 : 2'd0;
  rise: assert property (@(posedge clk) $rose(d) == (tick == 3'd3));
  fall: assert property (@(posedge clk) $fell(d) == (tick == 3'd4));
  same: assert property (@(posedge clk) $stable(d) == (tick == 3'd0 || tick == 3'd2 || tick == 3'd5));
  diff: assert property (@(posedge clk) $changed(d) == (tick == 3'd1 || tick == 3'd3 || tick == 3'd4));
  wrong: assert property (@(posedge clk) !$fell(d));
endmodule
