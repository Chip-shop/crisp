module main(input wire clk, input bit en);
  typedef enum logic [0:0] {OFF, ON} flag_t;
  flag_t q;
  always_comb q = en ? ON : OFF;
  p: assert property (@(posedge clk) (q == ON) == en);
endmodule
