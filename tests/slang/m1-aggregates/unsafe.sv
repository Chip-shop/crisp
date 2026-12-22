module tagged_scalar;
  enum bit { A, B } state = A;
endmodule

module condition(input wire clk, input struct packed { bit [2:0] hi; bit [4:0] lo; } a);
  p: assert property (@(posedge clk) a);
endmodule

module complement(input struct packed { bit [2:0] hi; bit [4:0] lo; } a);
  wire [7:0] y = ~a;
endmodule
