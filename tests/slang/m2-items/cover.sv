module main(input wire clk, input wire go, input wire stop);
  bit [2:0] age = 0;
  always @(posedge clk) age <= age + 3'd1;
  keep: assert property (@(posedge clk) age <= 3'd7);
  also: assert property (@(posedge clk) !go || !stop);
  limit: assume property (@(posedge clk) !stop);
  reach: cover property (@(posedge clk) age == 3'd2 && go);
  later: cover property (@(posedge clk) age == 3'd4);
  blocked: cover property (@(posedge clk) stop);
endmodule
