module main(input bit clk, en, d);
  bit held, q = 0;
  always_latch if (!clk) held = en;
  wire g = clk & held;
  always_ff @(posedge g) q <= d;
  mixed: assert property (@(posedge g) d |=> @(posedge clk) q);
  sample: assert property (@(posedge g) $past(d, 1, , @(posedge clk)));
  unbounded: assert property (@(posedge g) d ##[1:$] q);
  reset: assert property (@(posedge g) disable iff (q) d |=> q);
  huge: assert property (@(posedge g) d ##[1:128] q);
  deep: assert property (@(posedge g) $past(d, 1024)[*8]);
  always_ff @(posedge g) begin : scope
    automatic bit x;
    x = d;
    capture: assert property (x |=> q);
  end
  always_ff @(posedge g)
    if (d) guarded: assert property (1 |=> q);
endmodule
