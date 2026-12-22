// A compilation-unit alias keeps its target's range direction: q[7] is the
// least significant bit of an ascending [4:7] vector.
`ifdef BIT
typedef bit [4:7] w_t;
`else
typedef logic [4:7] w_t;
`endif
module main(input bit clk);
  w_t q;
  assign q = 4'b0001;
  lsb: assert property (@(posedge clk) q[7] == 1'b1);
endmodule
