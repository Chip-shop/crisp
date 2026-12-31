module child(input logic clk, rst_n, input logic [1:0] data, output logic err);
`ifdef STATE
  // The event-slot reference excludes system calls in continuous assignments.
  assign err = &data;
`else
  assign err = !$onehot0(data);
`endif
  check_err: assert property (@(posedge clk) disable iff (!rst_n)
                              !$onehot0(data) |-> err);
  enabled: assert property (@(posedge clk) disable iff (!rst_n) rst_n);
  mutant: assert property (@(posedge clk) disable iff (!rst_n) !err);
endmodule

module main(input logic clk, rst_n, other, input logic [1:0] data);
  logic q, err;
  always_ff @(posedge clk) q <= data[0];
`ifdef CROSS
  child u(other, rst_n, data, err);
`elsif STATE
  child u(clk, q, data, err);
`else
  wire alias_clk = clk;
  child u(alias_clk, rst_n, data, err);
`endif
endmodule
