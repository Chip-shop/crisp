module main(input wire clk, cond);
  wire [5:0] direct = 3'sb1x0;
  wire [5:0] selected = cond ? 3'sb1x0 : 6'b000000;
  sign_ext: assert property (@(posedge clk) direct[5:2] == 4'hf);
  zero_ext: assert property (@(posedge clk) selected[5:3] == 3'b000);
  arm: assert property (@(posedge clk) selected[2] == cond);
endmodule
