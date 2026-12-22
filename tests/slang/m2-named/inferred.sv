module main(input bit clk, rst, a);
  default clocking cb @(posedge clk); endclocking
  default disable iff (rst);
  property p(event c = $inferred_clock, bit d = $inferred_disable);
    @(c) disable iff (d) !rst;
  endproperty
  sequence s(bit x, event c = $inferred_clock);
    @(c) x;
  endsequence
  inherited: assert property (p());
  override_disable: assert property (p(, 1'b0));
  same: assert property (@(posedge clk) s(a == a));
  wrong: assert property (@(posedge clk) s(a));
endmodule
