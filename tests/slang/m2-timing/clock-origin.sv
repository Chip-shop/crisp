// Two registers on clocks that the cycle model cannot relate. It would tick
// both in every frame and prove that they stay equal, which is false.
interface clock_if; logic tick; endinterface
module counter(input tick, output reg [1:0] n);
  initial n = 0;
  always @(posedge tick) n <= n + 1;
endmodule
module main(input clk, input other, input [1:0] bus);
  wire [1:0] n, m;
`ifdef VECTOR
  counter a(bus[0], n), b(bus[1], m);
`elsif DIVIDED
  reg half = 0;
  always @(posedge clk) half <= !half;
  counter a(half, n), b(clk, m);
`elsif INTERFACE
  clock_if x(), y();
  assign x.tick = clk;
  assign y.tick = other;
  counter a(x.tick, n), b(y.tick, m);
`elsif EDGES
  reg [1:0] both = 0;
  always @(posedge clk or posedge other) both <= both + 1;
  assign n = both;
  counter b(clk, m);
`elsif UNDRIVEN
  wire open;
  counter a(open, n), b(clk, m);
`elsif LOOP
  // Slang drops this loop after 131072 steps, together with its clock.
  for(genvar i = 0; i < 140000; ++i) begin : row
    if(i == 139999) counter a(bus[0], n);
  end
  counter b(clk, m);
`endif
  always_comb same: assert(n == m);
endmodule
`ifdef TOPS
module second(input c1, input c2);
  reg [1:0] n = 0, m = 0;
  always @(posedge c1) n <= n + 1;
  always @(posedge c2) m <= m + 1;
  always_comb same: assert(n == m);
endmodule
`endif
