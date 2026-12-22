package p;
  parameter int W = 6;
endpackage

module main(input bit clk);
  typedef enum logic [p::W-1:0] { A = 7'h7F } e_t;
  e_t x;
  assign x = A;
  pa: assert property (@(posedge clk) x == 6'h3F);
endmodule
