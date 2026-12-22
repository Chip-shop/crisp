module main(input bit clk, input bit [3:0] a, b,
            input logic signed [3:0] s, t);
  logic [3:0] tmp, q, r;
  bit [3:0] clean;

  always @(posedge clk) begin
    tmp = a / b;
    q <= tmp;
    r <= a % b;
    clean = tmp;
    if (!b) begin
      zero: assert (tmp === 'x && a/b === 'x && a%b === 'x);
      cast: assert (!bit'(a/b) && !bit'(a%b) && !bit'(tmp) && clean == 0);
    end
    if (t === 0 || $isunknown({s,t}))
      unknown: assert (s/t === 'x && s%t === 'x);
    if (s === -7 && t === 2)
      signed_result: assert (s/t === -3 && s%t === -1);
  end

  saved: assert property (@(posedge clk) q === $past(a/b) && r === $past(a%b));
  persistent: assert property (@(posedge clk)
    !$past(b) |-> (q === 'x && r === 'x && !bit'(q)));
  hit: cover property (@(posedge clk) !a && !b && $past(a) != 0 && !$past(b));
endmodule
