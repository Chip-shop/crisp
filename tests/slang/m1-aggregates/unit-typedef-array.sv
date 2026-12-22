// A compilation-unit alias of an unpacked array of logic [4:7] keeps the element's
// direction and four-state tag: m[1][7] is the LSB; a committed X is not zero.
`ifdef BIT
typedef bit [4:7] mem_t [0:1];
`else
typedef logic [4:7] mem_t [0:1];
`endif
module main(input bit clk);
  mem_t m;
  initial begin m[0] = 4'b0000; m[1] = 4'b0001; end
  always @(posedge clk) begin m[0] <= 4'bxxxx; m[1] <= m[1]; end
  lsb: assert property (@(posedge clk) m[1][7] == 1'b1);
  zero: assert property (@(posedge clk) m[0] == 4'b0000);
endmodule
