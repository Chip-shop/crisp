module main(input wire clk);
  bit [2:0] t = 0;
  always_ff @(posedge clk) if(t < 3'd6) t <= t + 3'd1;
  sequence active; t == 1; endsequence
  sequence window; active ##2 (t == 3); endsequence
  property deadline; window |=> (t == 4); endproperty
  property too_late; window |=> (t == 5); endproperty
  keep: assert property (@(posedge clk) t <= 3'd6);
  good: assert property (@(posedge clk) deadline);
  wrong: assert property (@(posedge clk) too_late);
endmodule
