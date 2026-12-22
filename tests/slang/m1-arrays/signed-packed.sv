module main(input bit clk, sel,
            input bit signed [1:0][3:0] x, y, input bit [1:0][3:0] u, v);
  // Compare all input combinations against flat vectors of the same sign.
  wire signed [7:0] a = x, b = y;
  wire [7:0] c = u, d = v;
  wire [15:0] wide = x;
  wire [1:0][1:0][3:0] repacked = x;

  p_signed: assert property (@(posedge clk) (x < y) == (a < b));
  p_unsigned: assert property (@(posedge clk) (u < v) == (c < d));
  p_mixed: assert property (@(posedge clk) (x < u) == (a < c));
  p_div: assert property (@(posedge clk) b == 0 || x / y == a / b);
  p_shift: assert property (@(posedge clk)
    (x >>> 2) == (a >>> 2) && (u >>> 2) == (c >> 2));
  p_cond: assert property (@(posedge clk)
    ((sel ? x : y) < x) == ((sel ? a : b) < a));
  p_extend: assert property (@(posedge clk)
    wide == {{8{a[7]}}, a} && repacked == wide && (sel ? x : 16'h0) <= 16'hff);
  p_equal: assert property (@(posedge clk) (x == 16'shff80) == (a == 8'h80));
  p_cast: assert property (@(posedge clk)
    $unsigned(x) < 16'h100 && ($signed(u) < 0) == c[7]);
  p_select: assert property (@(posedge clk)
    (x[1] < y[1]) == (a[7:4] < b[7:4]) && (x[1:0] < y[1:0]) == ({a} < {b}));

  p_bad_signed: assert property (@(posedge clk) x != 8'h80 || y != 0 || x >= y);
  p_bad_unsigned: assert property (@(posedge clk) u != 8'h80 || v != 0 || u < v);
endmodule
