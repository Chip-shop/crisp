// Output ports can drive the parts of a word. Every settled view of the word
// must show the value of the port in the same slot.
module ff #(parameter W = 1)(input bit clk, input [W-1:0] d, output reg [W-1:0] q);
  initial q = 0;
  always @(posedge clk) q <= d;
endmodule

module inv(input a, output y);
  assign y = !a;
endmodule

module main(input bit clk1, clk2);
  typedef struct packed {logic [2:0] hi; logic lo;} pair_t;
  bit other = 0;
  always @(posedge clk2) other <= 1;

`ifdef CYCLE
  logic [1:0] loop;
  inv i0(loop[0], loop[1]);
  inv i1(loop[1], loop[0]);
  always_comb stuck: assert final (loop[0]);
`elsif OVERLAP
  wire [1:0] twice;
  ff #(2) f0(clk1, 2'b11, twice);
  ff f1(clk1, 1'b0, twice[0]);
  always_comb both: assert final (!twice[0]);
`else
  logic [1:0] bits;
  logic [7:0] ranges;
  pair_t pair;
  logic [2:0] words [2];
  logic [2:0] chain;
  logic [3:0] open;
  ff b0(clk1, 1'b1, bits[0]);
  ff b1(clk1, 1'b1, bits[1]);
  ff #(4) r0(clk1, 4'd9, ranges[3:0]);
  ff #(4) r1(clk1, 4'd9, ranges[4 +: 4]);
  ff #(3) m0(clk1, 3'd5, pair.hi);
  ff m1(clk1, 1'b1, pair.lo);
  ff #(3) w0(clk1, 3'd5, words[0]);
  ff #(3) w1(clk1, 3'd5, words[1]);
  // A chain of instances through one word is not a cycle.
  ff c0(clk1, 1'b1, chain[0]);
  inv c1(chain[0], chain[1]);
  inv c2(chain[1], chain[2]);
  ff o0(clk1, 1'b1, open[0]);

  always_comb begin
    bit_final: assert final (!bits[0]);
    bit_deferred: assert #0 (!bits[0]);
    range_final: assert final (ranges[7:4] != 9);
    member_final: assert final (pair.hi != 5);
    word_final: assert final (words[1] != 5);
    chain_final: assert final (!chain[2]);
    open_final: assert final (!open[0]);
    same: assert final (
      bits[0] == bits[1] && ranges[3:0] == ranges[7:4] &&
      (pair.hi == 5) == pair.lo && words[0] == words[1] &&
      chain[0] == chain[2] && chain[0] != chain[1] && bits[0] == open[0]);
  end
`endif
endmodule
