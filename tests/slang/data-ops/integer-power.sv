module main(input bit clk, input bit signed [3:0] s, input bit signed [2:0] e,
            input bit [3:0] u, input bit [1:0] n);
  bit signed [7:0] y;
  bit [3:0] wrap, neg, odd;
  bit low;
  assign low = u ** -1;
  assign y = s ** e;
  assign wrap = u ** n;
  assign neg = u ** -2;
  assign odd = s ** -3;
  folded: assert property (@(posedge clk)
    8'd3 ** 40 == 8'd33 && (-8'sd1) ** -3 == -8'sd1 && 0 ** 0 == 1);
  zero_x: assert property (@(posedge clk) (4'd0 ** -1) === 4'bxxxx);
  runtime_x: assert property (@(posedge clk) $isunknown(s ** e) == (s == 0 && e < 0));
  scalar: assert property (@(posedge clk) low == (u == 1));
  direct: assert property (@(posedge clk) e == 0 |-> (s ** e) == 1);
  zero: assert property (@(posedge clk) e == 0 |-> y == 1);
  positive: assert property (@(posedge clk)
    e > 0 |-> y == (e == 1 ? s : e == 2 ? s*s : s*s*s));
  negative: assert property (@(posedge clk)
    e < 0 |-> y == (s == 1 ? 1 : s == -1 ? (e[0] ? -1 : 1) : 0));
  unsigned_base: assert property (@(posedge clk) neg == (u == 1 ? 1 : 0));
  parity: assert property (@(posedge clk) odd == (s == -1 ? 15 : s == 1 ? 1 : 0));
  truncation: assert property (@(posedge clk)
    wrap == 4'(n == 0 ? 1 : n == 1 ? u : n == 2 ? u*u : u*u*u));
  wrong: assert property (@(posedge clk) y >= 0);
  wrong_zero: assert property (@(posedge clk) n == 0 |-> wrap == u);
endmodule
