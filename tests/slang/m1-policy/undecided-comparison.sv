// Two-valued storage may have lost the x/z that these comparisons test.
module main(input clk, input logic [1:0] in, input bit [1:0] b);
  typedef struct packed {logic [1:0] hi; bit [1:0] lo;} mixed_t;
  logic [1:0] q = 2'bxx, r;
  logic s = 1'bx;
  mixed_t m = 4'b01xx;
  logic is_x, exact;
  always_comb is_x = q === 2'bxx;
  always_comb begin
    r = 2'b1x;
    exact = r === 2'b1x;
  end
  always @(posedge clk) q <= in;
  stored: assert property (@(posedge clk) q !== 2'bxx);
  read_x: assert property (@(posedge clk) in !== 2'b1z);
  division: assert property (@(posedge clk) (b / b) !== 2'bxx);
  no_literal: assert property (@(posedge clk) s === 0 || s === 1);
  member: assert property (@(posedge clk) m.lo !== 2'bxx);
  part: assert property (@(posedge clk) {m.lo[0], 1'b0} !== 2'bx0);
  rtl: assert property (@(posedge clk) !is_x);
  local_x: assert property (@(posedge clk) exact);
  two_state: assert property (@(posedge clk) b !== 2'b1z);
  converted: assert property (@(posedge clk) int'(s) === 0 || int'(s) === 1);
  known_bit: assert property (@(posedge clk) q === 2'b1x |-> q[1]);
  same: assert property (@(posedge clk) q === q);
endmodule
