module main(input bit A, B, x);
`ifdef DELAY
  p: assert property (@(posedge A) x ##2 @(posedge B) x);
`elsif RANGE
  p: assert property (@(posedge A) x ##[0:1] @(posedge B) x);
`elsif EMPTY
  p: assert property (@(posedge A) x[*0] ##1 @(posedge B) x);
`elsif CHOICE
  p: assert property (@(posedge A) (x or (x ##1 x)) |=> @(posedge B) x);
`elsif LOCAL
  property save;
    bit y;
    @(posedge A) (1, y = x) ##1 @(posedge B) x == y;
  endproperty
  p: assert property (save);
`else
  p: assert property (@(posedge A) x |-> s_eventually x);
`endif
endmodule
