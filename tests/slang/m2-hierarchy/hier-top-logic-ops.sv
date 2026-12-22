module child(input bit clk, input bit d, output bit q);
  always_ff @(posedge clk) q <= d;
endmodule

module main(
  input logic clk,
  input logic [3:0] a,
  input logic [3:0] b,
  input logic sel,
  input bit [7:0] v,
  output bit dummy
);
  child u(.clk(clk), .d(sel), .q(dummy));

  p_unary: assert property (@(posedge clk)
    1'b1 |=> ((+a == a) && (-(-a) == a) && (~(~a) == a) && (|a == (a != 4'd0)) && (!(!sel) == sel)));

  p_arith: assert property (@(posedge clk)
    1'b1 |=> (((a + b) - b == a) && (a * 4'd1 == a)));

  p_bitwise: assert property (@(posedge clk)
    1'b1 |=> ((((a & b) | (a & ~b)) == a) && (((a ^ b) ^ b) == a)));

  p_logical: assert property (@(posedge clk)
    1'b1 |=> ((!(sel && !sel)) && (sel || !sel) && (sel -> sel)));

  p_rel: assert property (@(posedge clk)
    1'b1 |=> ((a < b) || (a >= b)) && ((a <= b) || (a > b)));

  p_shift: assert property (@(posedge clk)
    1'b1 |=> (((a << 1) >> 1) == (a & 4'd7)));

  p_concat: assert property (@(posedge clk)
    1'b1 |=> ({2{a[1:0]}} == {a[1:0], a[1:0]}));

  p_cond: assert property (@(posedge clk)
    1'b1 |=> ((sel ? a : a) == a));

  p_cast: assert property (@(posedge clk)
    1'b1 |=> (logic'(dummy) == logic'(dummy)));

  p_select: assert property (@(posedge clk)
    1'b1 |=> ({a[3:2], a[1], a[0]} == a));

  p_const_calls: assert property (@(posedge clk)
    1'b1 |=> ((a[$clog2(4)-1:0] == a[1:0]) &&
              ({$bits(a){1'b0}} == 4'd0)));

  p_logic_idx_in: assert property (@(posedge clk)
    1'b1 |=> ((a != 4'd3) || (v[a] == v[3])));

  p_logic_idx_oob: assert property (@(posedge clk)
    1'b1 |=> ((a <= 4'd7) || (v[a] == 1'b0)));

  p_bad: assert property (@(posedge clk)
    1'b1 |=> ((a + 4'd1) == a));
endmodule
