`default_nettype none
`ifdef WARN
module child(input wire d);
endmodule
`endif
module main(input wire clk);
`ifdef WARN
  child u();
`endif
  for (genvar i = 0; i < 131073; ++i) begin : g
  end
`ifdef BAD
  wire q = undeclared_name;
`endif
  p: assert property (@(posedge clk) 1'b1);
endmodule
