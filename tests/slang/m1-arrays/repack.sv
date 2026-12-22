module main(input bit clk, input logic [7:0] a, b);
  logic [7:0] src [2:1];
  logic [1:0][3:0] dst [0:1], selected [0:1];
  assign src[2] = a;
  assign src[1] = b;
  assign dst = src;
  assign selected = 1'b1 ? dst : '{default:'0};
  wire [15:0] out = {~selected[0], selected[1]};
  order: assert property (@(posedge clk) out == {~a,b});
  swapped: assert property (@(posedge clk) out == {~b,a});
endmodule
