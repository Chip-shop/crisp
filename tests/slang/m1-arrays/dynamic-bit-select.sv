module main(
  input bit clk,
  input bit rst,
  input bit b_idx,
  input bit [3:0] u_idx,
  input bit [7:0] wide_u,
  input bit signed [7:0] wide_s,
  input logic [3:0] desc_v,
  input logic signed [3:0] sdesc_v,
  input logic [0:3] asc_v,
  input logic [7:4] desc_off_v,
  input logic [4:7] asc_off_v,
  input logic [0:0] one_v,
  input logic [3:3] one_off_v,
  input logic [7:4] arr [0:3]
);
  wire rtl_bit = desc_off_v[u_idx];

  property p_named_dyn;
    @(posedge clk) disable iff (rst)
      (u_idx >= 4 && u_idx <= 7) |-> (rtl_bit == desc_off_v[u_idx]);
  endproperty
  named_dyn: assert property(p_named_dyn);

  p_bool_in:  assert property (@(posedge clk) desc_v[b_idx] == (b_idx ? desc_v[1] : desc_v[0]));
  p_bool_oob: assert property (@(posedge clk) desc_off_v[b_idx] == 1'b0);
  p_desc_in:  assert property (@(posedge clk) (u_idx < 4) |-> (desc_v[u_idx] == ((desc_v >> u_idx) & 1'b1)));
  p_sdesc:    assert property (@(posedge clk) (u_idx == 3) |-> (sdesc_v[u_idx] == sdesc_v[3]));
  p_asc_0:    assert property (@(posedge clk) (u_idx == 0) |-> (asc_v[u_idx] == asc_v[0]));
  p_asc_3:    assert property (@(posedge clk) (u_idx == 3) |-> (asc_v[u_idx] == asc_v[3]));
  p_doff_4:   assert property (@(posedge clk) (u_idx == 4) |-> (desc_off_v[u_idx] == desc_off_v[4]));
  p_doff_7:   assert property (@(posedge clk) (u_idx == 7) |-> (desc_off_v[u_idx] == desc_off_v[7]));
  p_aoff_4:   assert property (@(posedge clk) (u_idx == 4) |-> (asc_off_v[u_idx] == asc_off_v[4]));
  p_aoff_7:   assert property (@(posedge clk) (u_idx == 7) |-> (asc_off_v[u_idx] == asc_off_v[7]));
  p_wide_u:   assert property (@(posedge clk) (wide_u == 8'd6) |-> (desc_off_v[wide_u] == desc_off_v[6]));
  p_wide_s:   assert property (@(posedge clk) (wide_s == 8'sd5) |-> (asc_off_v[wide_s] == asc_off_v[5]));
  p_one_in:   assert property (@(posedge clk) (wide_u == 8'd0) |-> (one_v[wide_u] == one_v[0]));
  p_one_oob:  assert property (@(posedge clk) (wide_u != 8'd0) |-> (one_v[wide_u] == 1'b0));
  p_ooff_in:  assert property (@(posedge clk) (u_idx == 3) |-> (one_off_v[u_idx] == one_off_v[3]));
  p_ooff_oob: assert property (@(posedge clk) (u_idx != 3) |-> (one_off_v[u_idx] == 1'b0));
  p_arr_bit:  assert property (@(posedge clk) (u_idx == 2 && wide_s == 8'sd6) |-> (arr[u_idx][wide_s] == arr[2][6]));
  p_bad:      assert property (@(posedge clk) (u_idx == 5) |-> (desc_off_v[u_idx] == desc_off_v[4]));
endmodule
