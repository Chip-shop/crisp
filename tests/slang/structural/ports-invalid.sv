module bus(inout wire [1:0] pad);
endmodule

module main(input bit [1:0] i);
  wire [3:0] pad;
  bus u(pad[i +: 2]);
endmodule
