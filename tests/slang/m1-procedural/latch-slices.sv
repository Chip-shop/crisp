module main(input bit clk, lo, hi, input bit [7:0] d);
  bit [7:0] q, r;
  bit [3:0] a [3:2], b [3:2];
  always_latch begin
    if (lo) begin q[3:0] <= d[3:0]; a[2] <= d[3:0]; end
    if (hi) begin q[7:4] <= d[7:4]; a[3] <= d[7:4]; end
  end
  always @* begin
    if (lo) begin r[3:0] = d[3:0]; b[2] = d[3:0]; end
    if (hi) begin r[7:4] = d[7:4]; b[3] = d[7:4]; end
  end
  wire [15:0] lows = {q[3:0], r[3:0], a[2], b[2]};
  wire [15:0] highs = {q[7:4], r[7:4], a[3], b[3]};
  open_lo: assert property (@(posedge clk) lo |-> lows == {4{d[3:0]}});
  open_hi: assert property (@(posedge clk) hi |-> highs == {4{d[7:4]}});
  hold_lo: assert property (@(posedge clk) 1 |=> lo || lows == $past(lows));
  hold_hi: assert property (@(posedge clk) 1 |=> hi || highs == $past(highs));
  wrong: assert property (@(posedge clk) lo |-> q == d);
endmodule
