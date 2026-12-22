module main(input bit clk, input bit [1:0] d);
  bit a [0:1];
  assign a[0]=d[0];
  assign a[1]=d[1];
  p: assert property (@(posedge clk) a[2] == 1'b0);
endmodule
