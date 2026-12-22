// Ordered comparisons of scalars compare one-bit values: a < b is !a && b. A comparison of two Booleans would
// otherwise be a fresh literal, refuting true claims and covering the impossible c_imp.
module main(input wire clk, input bit a, input bit b, input bit c);
  p_plain_lt: assert property (@(posedge clk) (a < b) == (!a && b));
  p_plain_le: assert property (@(posedge clk) (a <= b) == (!a || b));
  p_plain_gt: assert property (@(posedge clk) (a > b) == (a && !b));
  p_plain_ge: assert property (@(posedge clk) (a >= b) == (a || !b));
  p_cat_lt: assert property (@(posedge clk) {1'b0, (a < b)} == {1'b0, (!a && b)});
  p_cat_le: assert property (@(posedge clk) {1'b0, (a <= b)} == {1'b0, (!a || b)});
  p_cat_gt: assert property (@(posedge clk) {1'b0, (a > b)} == {1'b0, (a && !b)});
  p_cat_ge: assert property (@(posedge clk) {1'b0, (a >= b)} == {1'b0, (a || !b)});
  p_cond_lt: assert property (@(posedge clk) {1'b0, (c ? (a < b) : a)} == {1'b0, (c ? (!a && b) : a)});
  p_cond_le: assert property (@(posedge clk) {1'b0, (c ? (a <= b) : a)} == {1'b0, (c ? (!a || b) : a)});
  p_cond_gt: assert property (@(posedge clk) {1'b0, (c ? (a > b) : a)} == {1'b0, (c ? (a && !b) : a)});
  p_cond_ge: assert property (@(posedge clk) {1'b0, (c ? (a >= b) : a)} == {1'b0, (c ? (a || !b) : a)});
  p_rcond_lt: assert property (@(posedge clk) {1'b0, (c ? a : (a < b))} == {1'b0, (c ? a : (!a && b))});
  p_rcond_le: assert property (@(posedge clk) {1'b0, (c ? a : (a <= b))} == {1'b0, (c ? a : (!a || b))});
  p_rcond_gt: assert property (@(posedge clk) {1'b0, (c ? a : (a > b))} == {1'b0, (c ? a : (a && !b))});
  p_rcond_ge: assert property (@(posedge clk) {1'b0, (c ? a : (a >= b))} == {1'b0, (c ? a : (a || !b))});
  c_imp: cover property (@(posedge clk) (a < b) && a);
  c_lt: cover property (@(posedge clk) a < b);
endmodule
