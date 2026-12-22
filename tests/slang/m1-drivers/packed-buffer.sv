module main(input bit clk, input logic [1:0] d);
  logic [1:0][1:0] bus;
  wire [3:0] inv = ~bus;
  wire [1:0][1:0] buffered = ~inv;
  assign bus[0] = d;
`ifdef CYCLE
  assign bus[1] = buffered[1];
`else
  assign bus[1] = buffered[0];
`endif
  sibling: assert property (@(posedge clk) buffered[1] === ~(~d));
  loses_z: assert property (@(negedge clk) buffered[1] === d);
endmodule
