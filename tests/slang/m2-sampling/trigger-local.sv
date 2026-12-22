module main(input bit clk, en, input bit [3:0] d);
  bit [3:0] prev, prev2;
  bit last = 0, older = 0;
  always_ff @(posedge clk) begin
    last <= en;
    older <= last;
    prev <= d;
    prev2 <= prev;
  end
  sequence saved;
    bit [3:0] x;
    (en, x = d) ##[1:2] (x == d);
  endsequence
  sequence inv;
    bit [3:0] x = ~d;
    en ##1 (x == d);
  endsequence
  sequence slices;
    bit [7:4] x;
    (en, x[5:4] = d[1:0], x[6] = d[2], x[7] = d[3]) ##1 (x == d);
  endsequence
  slice_ok: assert property (@(posedge clk) slices.triggered == (last && prev == d));
  range_ok: assert property (@(posedge clk) saved.triggered ==
    ((last && prev == d) || (older && prev2 == d)));
  init_ok: assert property (@(posedge clk) inv.triggered == (last && ~prev == d));
  wrong: assert property (@(posedge clk) saved.triggered == (last && prev == d));
endmodule
