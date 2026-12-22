module main(input bit clk);
  typedef enum logic [1:0] {A = 2'b01, B = 2'b10} state_t;
  typedef state_t [2:1] pair_t;
  pair_t states;
  logic [3:0] ones;
  assign ones = '{default: '1};
  assign states = {A, B};
  order: assert property (@(posedge clk)
    states[2] == A && states[1] == B && ones == 4'hf);
  wrong: assert property (@(posedge clk) states[2] == B);
endmodule
