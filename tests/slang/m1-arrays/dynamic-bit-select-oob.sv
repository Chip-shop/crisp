module main(
  input bit clk,
  input bit [3:0] u_idx,
  input bit [7:0] wide_u,
  input bit signed [4:0] s_idx,
  input bit signed [7:0] wide_s,
  input bit [3:0] v30,
  input bit [7:4] v74,
  input bit [4:7] v47
);
  // Out of range above upper bound must deterministically read 0 (never 1).
  p_hi_30_zero: assert property (@(posedge clk) (u_idx > 3) |-> (v30[u_idx] == 1'b0));
  p_hi_30_one:  assert property (@(posedge clk) (u_idx > 3) |-> (v30[u_idx] == 1'b1));
  p_hi_74_zero: assert property (@(posedge clk) (u_idx > 7) |-> (v74[u_idx] == 1'b0));
  p_hi_74_one:  assert property (@(posedge clk) (u_idx > 7) |-> (v74[u_idx] == 1'b1));
  p_hi_47_zero: assert property (@(posedge clk) (wide_u > 8'd7) |-> (v47[wide_u] == 1'b0));
  p_hi_47_one:  assert property (@(posedge clk) (wide_u > 8'd7) |-> (v47[wide_u] == 1'b1));

  // Out of range below lower bound must deterministically read 0 (never 1).
  p_lo_74_zero: assert property (@(posedge clk) (u_idx < 4) |-> (v74[u_idx] == 1'b0));
  p_lo_74_one:  assert property (@(posedge clk) (u_idx < 4) |-> (v74[u_idx] == 1'b1));
  p_lo_47_zero: assert property (@(posedge clk) (wide_u < 8'd4) |-> (v47[wide_u] == 1'b0));
  p_lo_47_one:  assert property (@(posedge clk) (wide_u < 8'd4) |-> (v47[wide_u] == 1'b1));

  // Signed negative index must deterministically read 0 (never 1).
  p_neg_30_zero: assert property (@(posedge clk) (s_idx < 0) |-> (v30[s_idx] == 1'b0));
  p_neg_30_one:  assert property (@(posedge clk) (s_idx < 0) |-> (v30[s_idx] == 1'b1));
  p_neg_74_zero: assert property (@(posedge clk) (s_idx < 0) |-> (v74[s_idx] == 1'b0));
  p_neg_74_one:  assert property (@(posedge clk) (s_idx < 0) |-> (v74[s_idx] == 1'b1));
  p_neg_47_zero: assert property (@(posedge clk) (wide_s < 0) |-> (v47[wide_s] == 1'b0));
  p_neg_47_one:  assert property (@(posedge clk) (wide_s < 0) |-> (v47[wide_s] == 1'b1));
endmodule
