// A constant array must not reach a QF_AUFBV solver as a quantifier.
module child(input logic [7:0] x [2][2], input logic [1:0] i,
             output logic [7:0] y);
  assign y = x[i[0]][i[1]];
endmodule

module main(input bit clk, input logic [1:0] i, input logic [3:0] d);
  logic [7:0] y;
  child c(.x('{default: '{default: '1}}), .i(i), .y(y));
  always_comb pattern: assert (y == 8'hff);

  logic [3:0] m [0:3];
  always_ff @(posedge clk) m[i] <= d;
  always_comb one_write: assert (m[0] != 9 || m[1] != 3);
  always_comb two_writes: assert (m[0] != 9);
endmodule
