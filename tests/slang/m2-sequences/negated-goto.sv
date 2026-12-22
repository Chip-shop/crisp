module main(input bit clk);
  bit a = 0;
  implicit_neg: assert property (@(posedge clk) not (a[->1]));
  implicit_pos: assert property (@(posedge clk) a[->1]);
  weak_neg: assert property (@(posedge clk) not weak(a[->1]));
  strong_neg: assert property (@(posedge clk) not strong(a[->1]));
  explicit_weak: assert property (@(posedge clk) weak(a[->1]));
  explicit_strong: assert property (@(posedge clk) strong(a[->1]));
endmodule
