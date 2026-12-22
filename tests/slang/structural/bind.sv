module target(input bit clk, d);
  bit q;
  always_ff @(posedge clk) q <= d;
endmodule

module monitor(input bit clk, d, q);
  samples: assert property (@(posedge clk) 1 |=> q == $past(d));
endmodule

module probe(input bit clk, sample);
  zero: assert property (@(posedge clk) !sample);
endmodule

module main(input bit clk, d);
  target first(clk, d);
  target second(clk, !d);
endmodule

bind target monitor m(.*);
bind main.second probe p(.clk(clk), .sample(q));
