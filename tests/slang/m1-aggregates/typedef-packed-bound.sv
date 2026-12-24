package p;
  parameter int W = 2;
endpackage

module main(input bit clk, input logic [15:0] x);
  typedef logic [7:0] byte_t;
  typedef byte_t [p::W-1:0] pkg_pair_t;
  pkg_pair_t v = 16'h0000;
  always @(posedge clk) v <= x;
  p_ok: assert property (@(posedge clk) 1 |=> v == $past(x));
  wrong: assert property (@(posedge clk) v[1] == v[0]);
endmodule
