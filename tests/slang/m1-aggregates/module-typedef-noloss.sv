module main(input bit clk, input logic [7:0] x);
  typedef logic [7:0] byte_t;
  byte_t v = 8'h00;
  always @(posedge clk) v <= x;
  p_ok: assert property (@(posedge clk) v == v);
  cover property (@(posedge clk) v == x);
endmodule
