module main(input bit clk, input bit [7:0] x, input bit signed [3:0] y);
  typedef bit [7:0] word_t;
  typedef bit [3:0] pair_t [2:3];
  typedef bit [1:0] matrix_t [4:3][0:1];
  typedef bit [1:0][3:0] reverse_t;
  typedef bit [0:1][3:0] lanes_t;
  typedef struct packed { bit [2:0] hi; bit [4:0] lo; } packed_t;
  typedef union packed { word_t bits; packed_t fields; } view_t;
  typedef struct { bit [1:0] first [5:4]; bit signed [3:0] second; } src_t;
  typedef struct { bit signed [3:0] a; bit [3:0] b; } dst_t;
  pair_t p;
  matrix_t m;
  lanes_t lanes;
  word_t flat;
  view_t u;
  src_t s;
  dst_t d;
  always_comb begin
    p = pair_t'(x);
    m = matrix_t'(p);
    lanes = lanes_t'(reverse_t'(m));
    flat = word_t'(m);
    u = view_t'(p);
    s = src_t'(packed_t'(x));
    d = dst_t'(s);
  end
  order: assert property (@(posedge clk) p[2] == x[7:4] && p[3] == x[3:0]);
  nested: assert property (@(posedge clk) m[4][0] == x[7:6] && m[3][1] == x[1:0]);
  packed_order: assert property (@(posedge clk) lanes[0] == x[7:4] && flat == x);
  union_view: assert property (@(posedge clk) u.bits == x && u.fields.hi == x[7:5]);
  fields: assert property (@(posedge clk) s.first[5] == x[7:6] && d.a == x[7:4] && d.b == x[3:0]);
  sizing: assert property (@(posedge clk) 8'(y) == {{4{y[3]}},y} && 1'(x) == x[0] && bit'(x) == x[0]);
  wrong: assert property (@(posedge clk) word_t'(p) == {x[3:0], x[7:4]});
endmodule
