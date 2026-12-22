module main(input bit clk, other);
  bit [3:0] q = 5;
  initial q = 9;
  always @(posedge clk) q <= q + 1;
  // Skip the second sample. Idle slots cannot move the reference.
  // A companion history on the other clock must be independent.
  wire take = q != 10;
  bit [3:0] a = 5, b = 5;
  always @(posedge clk) if (take) begin
    a <= q;
    b <= a;
  end
  first: assert property (@(posedge clk) $past(q, 1, take) == a);
  second: assert property (@(posedge clk) $past(q, 2, take, @(posedge clk)) == b);
  cold: cover property (@(posedge clk) q == 9 && $past(q, 2, take) == 5);
  warm: cover property (@(posedge clk) q == 12 && $past(q, 2, take) == 9);
  mutant: assert property (@(posedge clk) $past(q, 2, take) == 5);
  independent: cover property (@(posedge other) $past(q) == 5 && q == 12);
  explicit_other: cover property (@(posedge clk)
    q == 12 && $past(q, 1, , @(posedge other)) == 5);
  functions: assert property (@(posedge clk)
    $changed(q) == !$stable(q) && $stable(q) == (q == $past(q)) &&
    $rose(q) == (q[0] && !($past(q) & 1)) &&
    $fell(q) == (!q[0] && ($past(q) & 1)));
endmodule
