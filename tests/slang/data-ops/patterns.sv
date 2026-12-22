module main(input bit clk, input bit [3:0] a, b, c);
  typedef struct packed { bit [3:0] x, y; } pair_t;
  typedef struct { pair_t p; bit [3:0] tag; } entry_t;
  bit [3:0] pos [6:4], keyed [6:4], copies [2:4];
  pair_t pair, same;
  struct packed { bit [1:0] lo; bit [3:0] word; } mixed, fill;
  entry_t entry;
  typedef bit [3:0] nib_t;
  typedef struct { bit [1:0][3:0] lanes; bit flag; } row_t;
  row_t rows [4:3];
  always_comb begin
    pos = '{a, b, c};
    keyed = '{4: c, default: a};
    copies = '{3{b}};
    pair = '{y: b, x: a};
    same = '{2{c}};
    mixed = '{2{a}};
    fill = '{2{'1}};
    rows = '{4: '{lanes: '{0: b, default: c}, default: 1},
             nib_t: a, default: 0};
    entry = '{tag: c, p: '{default: b}};
  end
  positional: assert property (@(posedge clk) pos[6] == a && pos[5] == b && pos[4] == c);
  named: assert property (@(posedge clk) keyed[6] == a && keyed[5] == a && keyed[4] == c);
  repeated: assert property (@(posedge clk) copies[2] == b && copies[4] == b);
  fields: assert property (@(posedge clk) pair == {a,b} && same == {c,c});
  resize: assert property (@(posedge clk) mixed == {a[1:0],a} && fill == '1);
  nested: assert property (@(posedge clk) entry.p.x == b && entry.p.y == b && entry.tag == c);
  keys: assert property (@(posedge clk) rows[4].lanes == {c,b} && rows[4].flag &&
    rows[3].lanes == {a,a} && !rows[3].flag);
  bad_key: assert property (@(posedge clk) keyed[6] == c);
  bad_field: assert property (@(posedge clk) pair.y == a);
endmodule
