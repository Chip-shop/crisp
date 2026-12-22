module main(input logic clk, other, input logic [2:0] n);
  default clocking cb @(posedge clk); endclocking
  logic [3:0] t = 0;
  always_ff @(posedge clk) t <= t + 1;
  logic q = 0, r = 0;
  logic [3:0] visits = 0;
  logic [3:0] sampled = 15;
`ifdef DYNAMIC
  initial repeat (n) @(posedge clk) q <= 1;
`elsif DYNAMIC_NBA
  initial q <= repeat (n) @(posedge clk) t[0];
`elsif DYNAMIC_CYCLE
  initial ##(n) q <= 1;
`elsif MISMATCH
  initial repeat (2) @(posedge other) q <= 1;
`elsif LOOP
  always @(posedge clk) ##2 q <= 1;
`else
  initial begin
    repeat (0) @(posedge clk) q <= 1;
    repeat (3) @(posedge clk);
    q <= 1;
    ##1 q <= 0;
  end
  initial begin
    ##2 check_tick: assert(t == 1);
    ##0 check_wrong: assert(t != 1);
    ##1 r <= 1;
  end
  initial repeat (2) @(posedge clk) visits <= visits + 1;
  twice: assert property (@(posedge clk) visits == (t < 2 ? t : 2));
  initial sampled <= repeat (2) @(posedge clk) t;
  pulse: assert property (@(posedge clk) q == (t == 3));
  wrong: assert property (@(posedge clk) !q);
  delayed: assert property (@(posedge clk) r == (t >= 3));
  captured: assert property (@(posedge clk) sampled == (t < 2 ? 15 : 0));
`endif
endmodule
