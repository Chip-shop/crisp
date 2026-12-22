// The clock that a local check samples on (spec 25).

// The clock port has another name than [design] clock.
module named_clock_child(input logic clk_en, ck, output logic q);
  initial q = 0;
  always_ff @(posedge ck) if (clk_en) q <= 1;
endmodule
module named_clock_top(input logic clk, en, output logic q);
  named_clock_child u_child(.clk_en(en), .ck(clk), .q);
  p_stays: assert property (@(posedge clk) q |=> q);
endmodule

// No port of the checked instance is on the clock.
module no_clock_child(input logic [3:0] a, output logic [3:0] y);
  assign y = a & 4'd7;
endmodule
module no_clock_top(input logic clk, input logic [3:0] a, output logic [3:0] y);
  no_clock_child u_child(.a, .y);
  p_small: assert property (@(posedge clk) y < 8);
endmodule

// The instance's clk is gated: q does not toggle at each tick of the top's clk.
module gated_clock_child(input logic clk, output logic q);
  initial q = 0;
  always_ff @(posedge clk) q <= !q;
endmodule
module gated_clock_top(input logic clk, en, output logic q, r);
  wire gclk = clk & en;
  gated_clock_child u_gated(.clk(gclk), .q);
  gated_clock_child u_free(.clk(clk), .q(r));
  p_toggles: assert property (@(posedge clk) disable iff (0) q |=> !q);
endmodule

// One clock on two ports: alone, the instance has two clocks.
module two_ports_child(input logic ca, cb, rst, output logic [3:0] q, r);
  initial q = 0;
  initial r = 0;
  always_ff @(posedge ca) q <= q + 1;
  always_ff @(posedge cb) r <= r + 1;
endmodule
module two_ports_top(input logic clk, rst, output logic [3:0] q, r);
  two_ports_child u_child(.ca(clk), .cb(clk), .rst, .q, .r);
  p_below: assert property (@(posedge clk) disable iff (rst) q != 4);
endmodule

// p_other is sampled on clk2, but q steps with clk.
module default_clock_child(input logic clk, d, output logic q);
  initial q = 0;
  always_ff @(posedge clk) q <= d;
endmodule
module default_clock_top(input logic clk, clk2, d, output logic q, r);
  default_clock_child u_one(.clk(clk), .d, .q);
  default_clock_child u_two(.clk(clk2), .d, .q(r));
  default clocking cb @(posedge clk2); endclocking
  p_other: assert property (d |=> q);
  p_same: assert property (@(posedge clk) d |=> q);
endmodule
