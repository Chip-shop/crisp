package words;
  typedef struct word_t;
  typedef struct packed signed { bit sign; bit [6:0] payload; } word_t;
  typedef union packed signed { bit [7:0] raw; word_t fields; } view_t;
  typedef type(word_t) copy_t;
endpackage

module main(input bit clk, sel, input bit signed [7:0] a, b);
  import words::*;
  copy_t x;
  view_t y;
  assign x = a;
  assign y = b;
  var type(x) z;
  assign z = type(x)'(b);
  wire [15:0] wide = y;
  wire [7:0] u = b;

  signs: assert property (@(posedge clk) (x < 0) == a[7] && (y < 0) == b[7]);
  slices: assert property (@(posedge clk) x[7] == a[7] && y[6:0] == b[6:0]);
  fields: assert property (@(posedge clk) x.sign == a[7] && y.raw == u && z == y.fields);
  order: assert property (@(posedge clk) (x < y) == (a < b) && (x < u) == (a < u));
  math: assert property (@(posedge clk) x + y == a + b && (y >>> 2) == (b >>> 2));
  div: assert property (@(posedge clk) b == 0 || x / y == a / b);
  extend: assert property (@(posedge clk)
    wide == {{8{b[7]}}, b} && (sel ? x : 16'h0) <= 16'hff);
  signed_value: assert property (@(posedge clk) y >= 0);
endmodule
