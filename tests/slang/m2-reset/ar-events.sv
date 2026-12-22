// An initially inactive reset may pulse entirely between rising edges.
module main(input clk, rst, rst_n);
  bit a = 1, b = 1, c = 1, d = 1;
  bit released = 0;
  always_comb polarity: assume (rst != rst_n);
  initial baseline: assume (!rst && !clk);

  always_ff @(posedge clk or posedge rst)
    if (rst) a <= 0; else a <= 1;
  always @(posedge rst, posedge clk)
    if (rst) b <= 0; else b <= 1;
  always_ff @(negedge rst_n or posedge clk)
    if (!rst_n) c <= 0; else c <= 1;
  always @(posedge clk or negedge rst_n)
    if (!rst_n) d <= 0; else d <= 1;

  always_comb agree: assert (a == b && b == c && c == d);
  always @(negedge rst) begin
    priority_check: assert (!a);
    released <= !clk;
  end
  always @(posedge clk) begin
    if (!rst && released) begin
      after_pulse: cover (!a);
      one: assert (a);
    end
  end
endmodule

// Every assertion coincides with a falling clock. Every release is idle
// for the clocked writer. Active reset also overrides the initializer.
module simultaneous(input clk, rst);
  bit q = 1;
  always_comb linked: assume (rst == !clk);
  always_ff @(posedge rst or negedge clk)
    if (rst) begin
      q <= 0;
      triggered: cover (q);
    end
    else q <= 1;
  always @(posedge clk) priority_check: assert (!q);
  always @(negedge rst) release_check: cover (!q);
endmodule

module held(input clk, rst);
  bit q = 1;
  always_comb levels: assume (clk && rst);
  always @(posedge clk or posedge rst)
    if (rst) begin
      q <= 0;
      phantom: assert (0);
    end
    else q <= 1;
  always_comb reset_wins: assert (!q);
  always_comb mutant: assert (q);
endmodule
