module main(input wire clk);
  bit [2:0] age = 0;
  always @(posedge clk) if (age < 3'd5) age <= age + 3'd1;
  wire d = age == 3'd0 ? 1'bx : age == 3'd1 ? 1'b1 : age == 3'd2 ? 1'bz : 1'b0;
  rise: assert property (@(posedge clk) age != 3'd1 || $rose(d));
  fall: assert property (@(posedge clk) age != 3'd3 || $fell(d));
  diff: assert property (@(posedge clk) age != 3'd2 || $changed(d));
endmodule
