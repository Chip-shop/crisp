module main(input bit clk, sel);
  bit b = 2'b0z;
  bit [1:0] v = 4'b11z1;
  bit c;
  always_comb c = sel ? 2'bz1 : 2'b1z;
  masked: assert property (@(posedge clk) !b && v == 2'b01);
  low_bit: assert property (@(posedge clk) c == sel);
endmodule
