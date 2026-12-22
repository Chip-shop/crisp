module main(input bit clk);
  typedef enum logic [5:0] { A = 7'h7F, B = 6'h01, C = 6'h01 } bad_t;
  bad_t x;
  assign x = A;
  p: assert property (@(posedge clk) x == 6'h3F);
endmodule
