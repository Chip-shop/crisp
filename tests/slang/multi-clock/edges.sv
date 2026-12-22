module capture(input clk, d, output reg q);
  initial q = 0;
  always @(posedge clk) q <= d;
endmodule

module main(input a, b, en);
  bit x = 0, y = 1;
  bit [1:0] pair = 0;
  wire alias_a = a;
  wire first, second, gated, inline_gate;
  capture u(alias_a, y, first);
  capture v(a, y, second);
  wire g = a & en;
  capture w(g, 1'b1, gated);
  capture z(a & en, 1'b1, inline_gate);

  always_ff @(posedge a) x <= y;
  always_ff @(posedge b) y <= x;
  always @(posedge a) pair[0] <= 1;
  always @(negedge a) pair[1] <= 1;

  always_comb begin
    aliases: assert (first == x && second == first && gated == inline_gate);
    separate: cover (x == y);
    swap: cover (x && !y);
    opposite: cover (pair == 3);
    mutant: assert (!x);
  end
endmodule

module high(input clk, en);
  bit seen = 0;
  wire gate = clk & en;
  always_comb held: assume (clk);
  always @(posedge clk) phantom: assert (0);
  always @(posedge gate) begin
    seen <= 1;
    active: assert (clk && en);
    enabled: cover (!seen);
    mutant: assert (!en);
  end
endmodule

module controlled(input clk, en);
  initial low: assume (!clk && !en);
  always @(posedge clk) begin
    permit: assume (en);
    checked: assert (en);
    hit: cover (en);
    if (0) unreachable: assert (0);
  end
  always_comb idle: cover (!en);
endmodule
