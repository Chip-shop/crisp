module forward(input clk, output passed);
  assign passed = clk;
endmodule
module mixed(input a, b, output bit y);
  always @(posedge a) y <= b;
  p: assert property (@(posedge b) y);
endmodule

module ambiguous(input clk, other, output bit y);
  wire sample;
  assign sample = clk;
  assign sample = other;
  always @(posedge sample) y <= 1;
endmodule

module pipeline(input clk);
  wire forwarded, sample;
  forward u(clk, forwarded);
  assign sample = forwarded;
  bit first = 1, second = 0;
  always_ff @(posedge clk) first <= 0;
  always_ff @(posedge sample) second <= first;
  wire inactive = !first;
`ifdef EXTRA_DRIVER
  assign inactive = clk;
`endif
  p_control: assert property (@(posedge sample) first |-> !inactive);
  p_data: assert property (@(posedge clk) !first |-> second == $past(first));
  p_sample: assert property (@(posedge clk)
    second == $past(first, , , @(posedge sample)) || first);
  p_bad: assert property (@(posedge sample) !second);
endmodule

module capture(input clk, d, output bit q);
  always_ff @(posedge clk) q <= d;
endmodule

module gated_input(input clk, en, d, output wire q);
  capture u(clk & en, d, q);
endmodule
