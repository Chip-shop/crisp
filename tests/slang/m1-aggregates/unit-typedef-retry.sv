// A compilation-unit typedef with an unsupported parallel antecedent. Native
// decides followed-by differently, so it must not get the whole design.
typedef logic [1:0] pair_t;
module main(input bit clk, a);
  pair_t r = 0;
  always @(posedge clk) r <= {r[0], a};
  ok: assert property (@(posedge clk) r[0] == r[0]);
  fb: assert property (@(posedge clk) (a ##[0:1] a and a) #-# r[0] == a);
endmodule
