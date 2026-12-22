module main(input logic clk, input logic [1:0] d, input logic enable);
  logic [1:0] q = 2'bz1, a = 2'bz1, b = 2'bz1;
  logic take;

  initial q = 2'b0x;
  always @(posedge clk) begin
    q <= d;
    take <= enable;
    if (take) begin
      a <= q;
      b <= a;
    end
  end

  first: assert property (@(posedge clk) $past(q, 1, take) === a);
  second: assert property (@(posedge clk)
    $past(q, 2, take, @(posedge clk)) === b);
  functions: assert property (@(posedge clk)
    $sampled(d) === d && $stable(d) == (d === $past(d)) &&
    $changed(d) == (d !== $past(d)) &&
    $rose(d) == (d[0] === 1'b1 && $past(d[0]) !== 1'b1) &&
    $fell(d) == (d[0] === 1'b0 && $past(d[0]) !== 1'b0));
  cold: cover property (@(posedge clk)
    q === 2'b0x && $past(q) === 2'bz1 && $past(d) === 'x);
  warm: cover property (@(posedge clk)
    d === 2'bxz && $past(d) === 2'bzx && $changed(d));
endmodule
