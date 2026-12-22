module main(input bit clk, input logic a, b);
`ifdef DRIVERS
  wire w;
  assign w = a;
  assign w = b;
  p: assert property (@(posedge clk) w === 1'bx);
`else
  restrict_inputs: assume property (@(posedge clk) a == b);
  p: assert property (@(posedge clk) a === b);
`endif
endmodule
