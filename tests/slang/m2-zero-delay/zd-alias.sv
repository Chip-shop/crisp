// A plain port connection is a continuous alias (IEEE 1800-2017 23.3.3): a
// `#0` variable may drive a child input port, or be its module's output port,
// when every alias obeys the same rules (as for a start register or a
// loop-init flag). Any other use of an alias keeps "statement Timed".
module fsm(input bit clk, input bit ap_start, output bit busy);
  bit state, next;
`ifdef PINIT
  bit seen;
  initial seen = ap_start;
`elsif PEVENT
  bit seen;
  always @(posedge ap_start) seen <= 1'b1;
`endif
  always_comb next = ap_start | state;
  always_ff @(posedge clk) state <= next & ap_start;
  assign busy = ap_start;
endmodule
module pipe(clk, ap_loop_init);
  input bit clk;
  output ap_loop_init;
  reg ap_loop_init;
  initial begin
    #0 ap_loop_init = 1'b1;
  end
  always @(posedge clk) ap_loop_init <= ap_loop_init;
endmodule
module bidir(inout wire x);
endmodule
module main(input bit clk, input bit d);
`ifdef OUT
  wire loop_init;
`ifdef UNCONN
  // An unconnected output has no plain parent actual.
  pipe u(.clk(clk), .ap_loop_init());
`else
  pipe u(.clk(clk), .ap_loop_init(loop_init));
`endif
`ifdef OWRITE
  assign loop_init = d;
`elsif INOUT
  bidir b(.x(loop_init));
`endif
  wire oi = loop_init;
  init: assert property (@(posedge clk) oi == 1'b1);
`else
  reg start_reg;
  initial begin
    #0 start_reg = 1'b0;
  end
  always @(posedge clk) start_reg <= start_reg;
  wire busy;
  fsm u(.clk(clk), .ap_start(start_reg), .busy(busy));
  wire ob = busy;
  idle: assert property (@(posedge clk) ob == 1'b0);
`endif
endmodule
