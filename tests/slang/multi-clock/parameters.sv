module main #(parameter type lane_t = logic [1:0],
              parameter int unsigned Depth = 2,
              parameter lane_t Reset = 2'b01)
  (input logic clk, rst_n, input logic [7:0] d);
  lane_t [2**Depth-1:0] lanes;
  (* async_reg *) lane_t q;
  assign lanes = d;
  wire [1:0] sampled;
  assign sampled[0] = d[6];
  assign sampled[1] = d[7];
  check_slices: assert property (@(posedge clk) sampled == lanes[3]);
  always_ff @(posedge clk or negedge rst_n)
`ifdef DYNAMIC
    if (!rst_n) q <= lanes[0];
`else
    if (!rst_n) q <= ~Reset;
`endif
    else q <= lanes[3];

  always_comb begin
    high: assert (lanes[3] == d[7:6]);
  end
  initial begin
    reset: assert (rst_n || q == 2'b10);
  end
endmodule
