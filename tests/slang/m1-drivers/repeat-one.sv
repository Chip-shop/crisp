module main(input wire clk, d);
  tri1 [3:0] z = {4{1'bz}};
  wire [3:0] x = {4{1'bx}};
  wire [3:0] data = {4{d}};
  pull: assert property (@(posedge clk) z == 4'hf);
  copy: assert property (@(posedge clk) data == (d ? 4'hf : 4'h0));
  independent: assert property (@(posedge clk) x[3] == x[0]);
endmodule
