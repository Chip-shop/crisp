// A fresh attempt sees the NBA, even on the first edge. Its body sees
// the old bit. Reset assertions that coincide with an edge cancel it.
module main(input bit clk, rst_n);
  bit busy = 1, sync = 1, async_q = 0, startup = 1;
  always_ff @(posedge clk) begin
    busy <= !busy;
    startup <= 0;
    sync <= !rst_n ? 1 : !sync;
  end
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) async_q <= 0; else async_q <= !async_q;

  wire mixed = rst_n && !busy;
  logic masked;
  assign masked = !rst_n || busy;
  bit from_comb;
  always_comb from_comb = mixed || !rst_n;
  default disable iff (busy);
  inherited: assert property (@(posedge clk) busy);
  first: assert property (@(posedge clk) !busy);
  sync_ok: assert property (@(posedge clk) disable iff (sync) sync);
  sync_bad: assert property (@(posedge clk) disable iff (sync) !sync);
  async_ok: assert property (@(posedge clk) disable iff (!async_q) !async_q);
  async_bad: assert property (@(posedge clk) disable iff (!async_q) async_q);
  combined: assert property (@(posedge clk) disable iff (masked) busy);
  combined_bad: assert property (@(posedge clk) disable iff (masked) !busy);
  mixed_ok: assert property (@(posedge clk) disable iff (from_comb) !busy);
  mixed_bad: assert property (@(posedge clk) disable iff (mixed) busy);
  canceled: assert property (@(posedge clk) disable iff (busy) 1 |=> busy && !busy);
  delayed_bad: assert property (@(posedge clk) disable iff (startup)
                                 busy |=> busy);
`ifdef LOOP
  wire a, b;
  assign a = b && busy;
  assign b = !a;
  bad: assert property (@(posedge clk) disable iff (a) busy);
`endif
`ifdef NEGATIVE
  nonseparable: assert property (@(posedge clk) disable iff (mixed) 1 |=> busy && !busy);
`endif
endmodule
