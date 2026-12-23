module main(input wire clk, input logic [3:0] a);
  logic [3:0] t = 0;
  always @(posedge clk) if (t < 4'd10) t <= t + 4'd1;
  logic [3:0] q = 0;
  always @(posedge clk) q <= a;
  wire [3:0] w = t;
  // Each $past reads a frame >= 0 in every attempt.
  delay: assert property (@(posedge clk) ##1 $past(w) <= t);
  next_q: assert property (@(posedge clk) 1 |=> q == $past(a));
  next_bad: assert property (@(posedge clk) 1 |=> q != $past(a));
  onehot: assert property (@(posedge clk) $onehot(a) |=> $onehot($past(a)));
  deep: assert property (@(posedge clk) ##2 $past(t, 2) + 4'd2 >= t);
  deep_bad: assert property (@(posedge clk) ##2 $past(t, 2) + 4'd1 >= t);
  seq: assert property (@(posedge clk) t == 4'd1 ##1 t == 4'd2 |=> $past(t, 2) == 4'd1);
  nt: assert property (@(posedge clk) nexttime ($past(t) <= t));
  one_next: assert property (@(posedge clk) 1 |=> $past(t) <= t);
  // empty ##3 s is ##2 s: frame 2 >= depth 2.
  empty_d3: assert property (@(posedge clk) 1[*0] ##3 $past(t, 2) <= t);
  win: assert property (@(posedge clk) always [1:2] $past(t) <= 4'd10);
  win_bad: assert property (@(posedge clk) always [1:2] $past(t) < 4'd7);
endmodule
