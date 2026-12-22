primitive sparse(y, d);
  output y;
  input d;
  table
    1 : 1;
  endtable
endprimitive
module main(input bit clk, input logic [3:0] a, input bit [2:0] i, input bit d,
            input logic [1:0][1:0][1:0] lanes);
  typedef enum logic [2:0] {A = 1, B = 3} e_t;
  e_t e;
  bit x, z, u;
  wire l;
  sparse ub(u, d);
  sparse ul(l, d);
  bit [3:0] q, r;
  bit [1:0] sl;
  logic xx;
  logic [3:0] qq;
  typedef bit [1:0] pair_t;
  typedef bit [3:0] word_t;
  bit via_sel, low;
  pair_t via_part;
  word_t via_div, via_mod, via_lane;
  logic [1:0] raw_part;
  logic [3:0] raw_mod;
  always_comb begin
    automatic logic [1:0][1:0] lane = lanes[i];
    automatic logic elem = a[i];
    automatic logic [1:0] part_tmp = a[i +: 2];
    logic [3:0] quotient, remainder;
    quotient = a / i;
    remainder = a % i;
    via_lane = word_t'(lane);
    via_sel = bit'(elem);
    via_part = pair_t'(part_tmp);
    low = bit'(quotient);
    via_div = word_t'(quotient);
    via_mod = word_t'(remainder);
    raw_part = part_tmp;
    raw_mod = remainder;
    x = a[i];
    z = a / 0;
    q = a / i;
    r = a % i;
    sl = a[i +: 2];
    e = e_t'(i);
    xx = elem;
    qq = a / 0;
  end
  sel: assert property (@(posedge clk) i > 3 |-> !bit'(a[i]) && !x && sl == 0);
  part: assert property (@(posedge clk) i == 3 |-> sl == {1'b0,a[3]});
  div: assert property (@(posedge clk) !bit'(a / 0) && !z);
  mod: assert property (@(posedge clk) i == 0 |-> q == 0 && r == 0);
  lane_sel: assert property (@(posedge clk) i > 1 |-> via_lane == 0);
  locals: assert property (@(posedge clk)
    via_sel == x && via_part == sl && via_div == q && low == q[0] && via_mod == r);
  free_part: assert property (@(posedge clk) i == 3 |-> !raw_part[1]);
  free_mod: assert property (@(posedge clk) i == 0 |-> raw_mod == 0);
  inv: assert property (@(posedge clk) i == 7 |-> !bit'(e.next()) && !bit'(e.prev()));
  udp: assert property (@(posedge clk) u == d && bit'(l) == d);

  valid: assert property (@(posedge clk) i < 4 |-> x == a[i]);
  divide: assert property (@(posedge clk) i != 0 |-> q == a / i && r == a % i);
  free_sel: assert property (@(posedge clk) i > 3 |-> !xx);
  free_div: assert property (@(posedge clk) qq == 0);
  free_one: assert property (@(posedge clk) i > 3 |-> xx);
  free_nonzero: assert property (@(posedge clk) qq != 0);
  free_udp: assert property (@(posedge clk) l == d);
endmodule
