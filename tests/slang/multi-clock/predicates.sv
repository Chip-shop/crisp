module main(input bit a, b, input logic d);
  default clocking cb @(posedge a);
    default input #1step;
    input d;
  endclocking
  clocking fall @(negedge b);
    input d;
  endclocking
  property on_b;
    @(fall) b && fall.d == d;
  endproperty

  env: assume property (@(posedge a) d);
  bit first = 1;
  always_ff @(posedge a) first <= 0;
  cold: assert property (@(posedge a) !first ||
    ($rose(d) && !$fell(d) && $changed(d) && !$stable(d)));
  checked: assert property (!a && cb.d);
  hit_a: cover property (@(posedge a) d);
  checked_b: assert property (on_b);
  hit_b: cover property (@(fall) !d);
  mutant: assert property (@(negedge b) d);

  // The path sees the new d. Static data still sees the old d.
  always @(posedge a) begin
    automatic bit captured;
    captured = d;
    if (!d) begin
      sampled: assert property (!captured && $sampled(d) && !a);
      reached: cover property (d);
    end
  end
endmodule

module stopped(input bit a, d);
  always_comb high: assume (a);
  env: assume property (@(posedge a) !a);
  no_edge: assert property (@(posedge a) !a);
  no_hit: cover property (@(posedge a) 1);
  free: cover property (@(negedge d) 1);
endmodule
