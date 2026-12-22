module main(input bit clk, a);
  typedef struct s_t;
  s_t v;
  typedef struct packed { logic x; } s_t;
  always @(posedge clk) v.x <= a;
  p: assert property (@(posedge clk) 1 |=> v.x == $past(a));
endmodule
