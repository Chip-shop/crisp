module main(input bit [1:0][3:0] a, input bit [-1:-2][3:0] b);
  wire [3:0] x = a[65'h1_0000_0000_0000_0000];
  wire [3:0] y = b[64'hffff_ffff_ffff_ffff];
endmodule
