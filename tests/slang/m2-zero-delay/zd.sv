// `#0 v = CONST;` statements of an initial block made only of them lower as
// plain initial assignments when no time-0 code can observe the delay (as
// for a loop-init flag). Every other variant keeps "statement Timed".
// The checks read a and b through nets, as continuous reads are allowed.
module child(input bit c, input bit d);
endmodule
`ifdef COERCE
module main(input wire clk, input bit d);
`else
module main(input bit clk, input bit d);
`endif
`ifdef DECL
  reg a = 1'b0;
`else
  reg a;
`endif
  reg b, e, y, z;
`ifdef DECLREAD
  reg w = d;
`endif
`ifdef ALWAYS
  always @(posedge clk) #0 a = 1'b1;
`elsif ONE
  initial #1 a = 1'b1;
`elsif NONASSIGN
  initial #0 if(d) a = 1'b1;
`elsif TWO
  initial a = 1'b0;
  initial #0 a = 1'b1;
`elsif SAME
  initial begin #0 a = 1'b1; a = 1'b0; end
`elsif INC
  initial begin #0 a = 1'b1; a++; end
`elsif MIXED
  initial begin #0 a = 1'b1; b = 1'b0; end
`elsif READ
  initial #0 a = 1'b1;
  initial b = a;
`elsif READ2
  initial b = a;
  initial #0 a = 1'b1;
`elsif COMBREAD
  initial #0 a = 1'b1;
  assign y = a;
  initial z = y;
`elsif COMBCLOCK
  initial #0 a = 1'b1;
  wire c2 = a;
  always @(posedge c2) e <= d;
`elsif PORT
  initial #0 a = 1'b1;
  // An expression actual is not a plain alias.
  child u(.c(clk), .d(~a));
`elsif RHSVAR
  initial #0 a = d;
`elsif COMPOUND
  initial #0 a |= 1'b1;
`elsif INTRA
  initial #0 a = #1 1'b1;
`elsif COERCE
  // An input port driven inside the design is no event origin.
  initial #0 a = 1'b1;
  assign clk = a;
  always @(posedge clk) e <= d;
`elsif COMB
  always @* if(d) a = 1'b0;
  initial #0 a = 1'b1;
`else
  initial begin
    #0 a = 1'b1;
    #0 b <= 1'b0;
  end
`endif
`ifndef COMB
  always @(posedge clk) a <= a;
`endif
`ifndef READ
`ifndef READ2
`ifndef MIXED
  always @(posedge clk) b <= b;
`endif
`endif
`endif
  wire oa = a, ob = b;
  one: assert property (@(posedge clk) oa == 1'b1);
  zero: assert property (@(posedge clk) ob == 1'b0);
`ifdef READ
  // b reads the old a in the active region: b == 1 must not be provable.
  bread: assert property (@(posedge clk) ob == 1'b1);
`elsif READ2
  bread: assert property (@(posedge clk) ob == 1'b1);
`endif
endmodule
