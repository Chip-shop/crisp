// The earliest second rise requires (clk,c) = 00,10,01,00,10.
// The idle slot on release samples c high. Neither rise does.
module pulse(input bit clk, c);
  bit started = 0, released = 0;
  initial assume (!clk && !c);
  always_comb assume (!c || (started && !clk && !released));
  always @(negedge c) released <= 1;
  always @(posedge clk) begin
    assume (!started || released);
    started <= 1;
  end
  reached: cover property (@(posedge clk) released);
  rescue: assert property (@(posedge clk) accept_on(c) (!started |=> !released));
  fail: assert property (@(posedge clk) reject_on(c) (!started |=> released));
  sync_miss: assert property (@(posedge clk) sync_accept_on(c) (!started |=> !released));
  sync_ok: assert property (@(posedge clk) sync_reject_on(c) (!started |=> released));
  sync_rescue: assert property (@(posedge clk) sync_accept_on(released) (!started |=> !released));
  sync_fail: assert property (@(posedge clk) sync_reject_on(released) (!started |=> released));
  early_hit: cover property (@(posedge clk) accept_on(c) (!started ##1 !released));
  after: assert property (@(posedge clk) accept_on(c) !released);
  too_late: assert property (@(posedge clk) accept_on(c) clk);
  late: cover property (@(posedge clk) accept_on(c) clk);
  inner: assert property (@(posedge clk) !started |=> accept_on(c) !released);
  canceled: assert property (@(posedge clk) disable iff(c) reject_on(c) (!started |=> !released));
  no_hit: cover property (@(posedge clk) disable iff(c) (!started ##1 released));
endmodule

module nba(input bit clk, A);
  bit en = 0, done = 0;
  initial assume (!clk && !A);
  always @(posedge A) assume (!clk);
  always @(posedge clk) en <= 1;
  always @(posedge en) done <= 1;
  default disable iff (en);
  inherited: assert property (@(posedge clk) clk);
  disabled: cover property (@(posedge clk) accept_on(!clk) !clk);
  override_off: assert property (@(posedge clk) disable iff(0) clk);
  sampled: assert property (@(posedge clk) disable iff($sampled(en)) clk);
  abort_sample: assert property (@(posedge clk) disable iff(0)
                                 accept_on(done) clk);
  // At the first clk edge only L has clk && !en, only M has en && !done.
  // Both cancel an old wait. A same-slot launch sees only O.
  active: assert property (@(posedge A) disable iff(clk && !en)
                           !en |=> @(posedge clk) clk);
  middle: assert property (@(posedge A) disable iff(en && !done)
                           !en |=> @(posedge clk) clk);
  mutant: assert property (@(posedge A) disable iff(0)
                           !en |=> @(posedge clk) clk);
  fresh: cover property (@(posedge clk) disable iff(en && !done) !en);
  fresh_wait: assert property (@(posedge clk) disable iff(en && !done)
                               !en |=> clk);
  post: cover property (@(posedge clk) disable iff(done) !en);
endmodule
