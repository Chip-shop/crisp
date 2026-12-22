module main(input bit clk);
  typedef struct {bit b; logic [1:0] d;} s;
  s q;
  always_ff @(posedge clk) q <= '{1'b1,2'bxz};
  wrong: assert property (@(posedge clk) !q.b);
endmodule
