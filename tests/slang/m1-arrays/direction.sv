module copy(input bit [1:0][3:0] a, output bit [0:1][3:0] z);
  assign z = a;
endmodule

module compare(input wire clk, input bit [1:0][3:0] a, input bit [0:1][3:0] b);
  p: assert property (@(posedge clk) (a == b) == ((a[1] == b[0]) && (a[0] == b[1])));
endmodule
