module main(input bit clk, a, b, c, output supply1 hi);
  supply0 lo;
  wire u, v, w, x, y, z;
  wire [1:0] copies, inverted;
  and (u, a, b, c, hi);
  nand inv_and(v, a, b, c);
  or (w, a, b, c, lo);
  nor (x, a, b, c);
  xor (y, a, b, c);
  xnor (z, a, b, c);
  buf (copies[0], copies[1], a);
  not (inverted[0], inverted[1], b);

  prod: assert property (@(posedge clk) u == (a & b & c) && v == !u);
  sum: assert property (@(posedge clk) w == (a | b | c) && x == !w);
  parity: assert property (@(posedge clk) y == (a ^ b ^ c) && z == !y);
  fanout: assert property (@(posedge clk) copies == {2{a}} && inverted == {2{!b}});
  distinct: assert property (@(posedge clk) u == w);
endmodule
