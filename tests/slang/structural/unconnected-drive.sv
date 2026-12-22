`unconnected_drive pull1
module high(input wire x, output wire y);
  assign y = x;
endmodule

`unconnected_drive pull0
module low(input wire [2:0] x, output wire [2:0] y);
  assign y = x;
endmodule
`nounconnected_drive

module main(input bit clk);
  wire up, driven;
  wire [2:0] down;
  high open(.x(), .y(up));
  high connected(.x(1'b0), .y(driven));
  low open_low(.x(), .y(down));
  pulls: assert property (@(posedge clk) up && down == 0);
  explicit_value: assert property (@(posedge clk) !driven);
endmodule
