module main(input wire en, input bit [1:0][1:0] data, output wire [1:0] q);
  assign q = data[en ? 1'bx : 1'b0];
endmodule
