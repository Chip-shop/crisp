module split(.p({a, b}), .r({y[0], y[2:1]}));
  input [1:0] a;
  input b;
  output [2:0] y;
  assign y = {a, b};
endmodule

module main(input wire clk, input wire [2:0] d);
  wire [2:0] r, s;
  split named(.r(r), .p(d));
  split ordered(d, s);
  order_ok: assert property (@(posedge clk) r == {d[0], d[2:1]} && s == r);
  wrong: assert property (@(posedge clk) r == d);
endmodule
