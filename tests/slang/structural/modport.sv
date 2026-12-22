interface pair;
  bit [1:0] data;
  modport write(output .lo(data[0]), .hi(data[1]));
endinterface
module drive(pair.write p, input bit d);
  assign p.lo = d;
  assign p.hi = !d;
endmodule
module tap(p, y);
  pair p;
  output wire [1:0] y;
  assign y = p.data;
endmodule
module main(input bit clk, x);
  pair a(), b();
  drive d0(a, x), d1(b, !x);
  wire [1:0] y, z;
  tap t0(a, y), t1(b, z);
  distinct: assert property (@(posedge clk) y == {~x, x} && z == ~y);
endmodule
