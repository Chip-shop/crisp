module main(input wire clk, input wire [3:0] a);
  task t(input [3:0] v, output [3:0] q);
    logic [3:0] x;
    x = v;
    q = x;
  endtask
  logic [3:0] y;
  always_comb t(a,y);
  p: assert property (@(posedge clk) y == a);
endmodule
