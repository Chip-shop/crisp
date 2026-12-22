// A canonical process has immediate reset visibility, also as a legacy always.
`ifdef LEGACY
`define FF always
`else
`define FF always_ff
`endif
module main(input clk, rst, rst_n, a, other);
  reg b;
`ifdef SECOND_FIRST
  reg c; always_ff @(posedge other) c <= a;
`endif
`ifdef NEG
  `FF @(posedge clk or negedge rst_n) if (!rst_n) b <= 0; else b <= a;
`elsif EQZERO
  `FF @(posedge clk or negedge rst_n) if (rst_n == 0) b <= 0; else b <= a;
`elsif REVERSED
  `FF @(negedge rst_n or posedge clk) if (!rst_n) b <= 0; else b <= a;
`elsif MISMATCH
  `FF @(posedge clk or posedge rst) if (!rst) b <= 0; else b <= a;
`elsif LATE
  `FF @(posedge clk or posedge rst) begin b <= a; if (rst) b <= 0; end
`elsif UNTESTED
  `FF @(posedge clk or posedge other) b <= a;
`else
  `FF @(posedge clk or posedge rst) if (rst) b <= 0; else b <= a;
`endif
`ifdef SECOND
  reg c; always_ff @(posedge other) c <= a;
`endif
`ifdef NAMED
  property prop; @(posedge clk) disable iff (rst) b |-> a; endproperty
  p: assert property(prop);
`elsif PAST
  p: assert property(@(posedge clk) b |-> $past(a));
`elsif NEXT
  p: assert property(@(posedge clk) b |=> a);
`elsif DISABLE
  p: assert property(@(posedge clk) disable iff (rst) b |-> a);
`elsif LOW
  p: assert property(@(posedge clk) rst |-> !b);
`else
  p: assert property(@(posedge clk) b |-> a);
`endif
endmodule
