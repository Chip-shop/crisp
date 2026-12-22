module vector_event(input wire clk, input wire [3:0] bus, input wire d,
                    output reg q);
  always @(posedge bus) q <= d;
  p: assert property (@(posedge clk) !q);
endmodule
