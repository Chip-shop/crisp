module main(input bit [3:0] v, input logic [3:0] pattern, output bit hit);
  assign hit = v ==? pattern;
endmodule
