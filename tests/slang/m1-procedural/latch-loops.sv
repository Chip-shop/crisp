module copy_loop(input bit clk, input logic [1:0] d, output logic [1:0] q);
  integer i;
  always @(*) begin
    for (i = 0; i < 2; i = i + 1)
      q[i] = d[i];
  end
  bit a [0:1];
  always @* for (int j = 1; j >= 0; j--) a[j] = d[j];
  copied: assert property (@(posedge clk)
    q == d && i == 2 && {a[1], a[0]} == d);
endmodule

module latch_loops(input bit clk, input bit [1:0] en, d);
  bit [1:0] q, a [0:1];
  bit [1:0][1:0] rows;
  integer i;
  always @(*) begin
    for (i = 0; i < 2; i++)
      if (en[i]) begin
        q[i] = d[i];
        a[i] = d;
      end
  end
  always @* begin
    integer j;
    if (en[0])
      for (j = 0; j < 2; j++) rows[j] = d;
  end
  bit [1:0] r;
  always_latch repeat (2)
    foreach (r[k]) if (en[k]) r[k] <= d[k];

  wire [7:0] low = {q[0], r[0], a[0], rows};
  wire [3:0] high = {q[1], r[1], a[1]};
  open_lo: assert property (@(posedge clk)
    en[0] |-> low == {d[0], d[0], d, d, d});
  open_hi: assert property (@(posedge clk) en[1] |-> high == {d[1], d[1], d});
  hold_lo: assert property (@(posedge clk) 1 |=> en[0] || low == $past(low));
  hold_hi: assert property (@(posedge clk) 1 |=> en[1] || high == $past(high));
  wrong: assert property (@(posedge clk) q == d);
endmodule
