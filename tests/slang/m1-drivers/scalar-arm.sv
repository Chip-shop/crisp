// A scalar meets a one-bit vector: slang keeps the first arm's type in ?:, and gives an operation the scalar result type
// of its context while its operands stay bit [0:0]. Each arm and each operation must take one type.
module main(input wire clk, input bit a, input bit b, input bit c, input bit [0:0] u, input bit [0:0] v, input bit [1:0] s);
  p_arm: assert property (@(posedge clk) {1'b0, (c ? a : 1'b0)} == {1'b0, (c && a)});
  p_arm_mirror: assert property (@(posedge clk) {1'b0, (c ? 1'b0 : a)} == {1'b0, (!c && a)});
  p_arm_nested: assert property (@(posedge clk) {1'b0, (c ? a : (b ? 1'b0 : a))} == {1'b0, (c ? a : (a && !b))});
  p_arm_nested_mirror: assert property (@(posedge clk) {1'b0, (c ? (b ? 1'b0 : a) : a)} == {1'b0, (c ? (a && !b) : a)});
  p_res_mul: assert property (@(posedge clk) {1'b0, (c ? a : u * v)} == {1'b0, (c ? a : (u[0] && v[0]))});
  p_res_add: assert property (@(posedge clk) {1'b0, (c ? a : u + v)} == {1'b0, (c ? a : (u[0] != v[0]))});
  p_res_neg: assert property (@(posedge clk) {1'b0, (c ? a : -u)} == {1'b0, (c ? a : u[0])});
  p_res_shl: assert property (@(posedge clk) {1'b0, (c ? a : u << s)} == {1'b0, (c ? a : (u[0] && s == 2'd0))});
  p_res_not: assert property (@(posedge clk) {1'b0, (c ? a : ~u)} == {1'b0, (c ? a : !u[0])});
  p_mix_xor: assert property (@(posedge clk) {1'b0, a ^ v} == {1'b0, (a != v[0])});
  p_mix_and: assert property (@(posedge clk) {1'b0, a & v} == {1'b0, (a && v[0])});
  p_mix_or: assert property (@(posedge clk) {1'b0, a | v} == {1'b0, (a || v[0])});
  p_mix_xnor: assert property (@(posedge clk) {1'b0, a ~^ v} == {1'b0, (a == v[0])});
  p_arm_wrong: assert property (@(posedge clk) {1'b0, (c ? a : 1'b0)} == {1'b0, a});
endmodule
