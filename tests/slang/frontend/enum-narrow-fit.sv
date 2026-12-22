module main(input bit clk, input bit d);
  typedef enum logic [5:0] { A = 5'h01, B = 5'h15 } narrow_t;
  narrow_t x;
  assign x = d ? B : A;
  p_fit: assert property (@(posedge clk) d ? (x == 6'h15) : (x == 6'h01));
  p_wrong: assert property (@(posedge clk) x == 6'h01);
endmodule
