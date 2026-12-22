module child(inout wire port, input wire d);
  wire local_net;
  alias local_net = port;
  assign local_net = ~d;
endmodule
module and_net(inout wand w);
endmodule
module or_net(inout wor w);
endmodule
module main(input bit clk, input logic a, b);
  wire bus;
`ifdef CYCLE
  child u(bus, bus);
`elsif WIRED
  and_net u(bus);
  or_net v(bus);
`elsif WRITERS
  logic [2:0] q;
  always @(posedge clk) q[2:1] <= {a,b};
  always @(posedge clk) q[1:0] <= {a,b};
`elsif STRENGTH
  assign (strong1, strong0) bus = a;
`elsif RESISTIVE
  rnmos (bus, a, b);
`else
  trireg stored;
`endif
endmodule
