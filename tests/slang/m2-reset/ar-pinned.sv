// With bound 5 a failure of dut.one requires all five transitions in
// order. Each milestone becomes visible only in the following slot.
module pinned(input clk, rst);
  wire r;
  main dut(clk, rst, r);
  bit rose = 0, fell = 0, pulse = 0, released = 0;
  initial baseline: assume (!clk && !rst);
  always_comb begin
    late_reset: assume (!rst || fell);
    separate: assume (!rst || !clk);
  end
  always @(posedge clk) begin
    rose <= 1;
    after_release: assume (!rose || released);
  end
  always @(negedge clk) fell <= rose;
  always @(posedge rst) pulse <= fell;
  always @(negedge rst) released <= pulse;
endmodule
