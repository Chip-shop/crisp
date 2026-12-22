module complement(input bit [1:0][3:0] a, output wire [7:0] y);
  assign y = ~a;
endmodule

module condition(input wire clk, input bit [1:0][3:0] a);
  wire [7:0] x = a;
  p: assert property (@(posedge clk) x != 8'hF0 || a);
endmodule

module selector(input bit [1:0][3:0] a, input bit [8:0] b, output bit y);
  always_comb case(a)
    b: y = 1;
    default: y = 0;
  endcase
endmodule

module case_label(input bit [1:0][3:0] a, input logic [7:0] b, output bit y);
  always_comb case(b)
    a: y = 1;
    default: y = 0;
  endcase
endmodule
