// An indexed part-select wider than its vector reads the bits inside the
// vector. The others are x, or 0 for a two-state vector. A store writes only
// the bits inside.
module main(input bit clk, input logic [1:0] x, input bit [1:0] b,
            input logic i, input logic [3:0] v, input logic signed [3:0] s,
            input logic [3:0] d);
  wire [3:0] up = x[i +: 4];
  wire [3:0] down = x[i -: 4];
  wire [7:0] wide = v[s +: 8];
  wire [3:0] binary = b[i +: 4];
  logic [1:0] w;
  always_comb begin
    w = 2'b00;
    w[i +: 4] = d;
  end
  default clocking @(posedge clk); endclocking
`ifdef EXACT
  up_low: assert property (i == 0 |-> up === {2'bxx, x});
  up_high: assert property (i == 1 |-> up === {3'bxxx, x[1]});
  down_low: assert property (i == 0 |-> down === {x[0], 3'bxxx});
  wrong: assert property (i == 1 |-> up[3:1] === 3'b000);
`else
  up_low: assert property (i == 0 |-> up[1:0] == x);
  up_high: assert property (i == 1 |-> up[0] == x[1]);
  down_low: assert property (i == 0 |-> down[3] == x[0]);
  down_high: assert property (i == 1 |-> down[3:2] == x);
  below: assert property (s == -4'sd2 |-> wide[5:2] == v);
  above: assert property (s == 4'sd2 |-> wide[1:0] == v[3:2]);
  moving: assert property (s >= -4'sd2 && s <= 4'sd1 |-> wide[2] == v[s + 2]);
  store_low: assert property (i == 0 |-> w == d[1:0]);
  store_high: assert property (i == 1 |-> w == {d[0], 1'b0});
  binary_high: assert property (i == 1 |-> binary == {3'b000, b[1]});
  // A bit outside the vector is free: neither value holds.
  up_zero: assert property (i == 1 |-> up[3:1] == 3'b000);
  up_ones: assert property (i == 1 |-> up[3:1] == 3'b111);
  down_zero: assert property (i == 0 |-> down[2:0] == 3'b000);
  down_ones: assert property (i == 0 |-> down[2:0] == 3'b111);
  below_zero: assert property (s == -4'sd2 |-> wide[1:0] == 2'b00);
  below_ones: assert property (s == -4'sd2 |-> wide[1:0] == 2'b11);
  above_zero: assert property (s == 4'sd2 |-> wide[7:2] == 6'b000000);
  above_ones: assert property (s == 4'sd2 |-> wide[7:2] == 6'b111111);
`endif
endmodule
