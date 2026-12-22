module main(input bit clk, en, load, d);
  typedef struct packed { bit a, b; } packed_t;
  typedef struct { bit a, b; } unpacked_t;
  typedef union packed { packed_t fields; bit [1:0] bits; } view_t;
  packed_t p, lp;
  unpacked_t u, lu;
  view_t v;

  always_latch begin
    if (en) p.a = d;
    if (load) p.b = p.a;
    if (en) u.a = d;
    if (load) u.b = u.a;
    if (en) v.fields.a = d;
    if (load) v.fields.b = v.fields.a;
  end
  always @* begin
    if (en) lp.a = d;
    if (load) lp.b = lp.a;
    if (en) lu.a = d;
    if (load) lu.b = lu.a;
  end
  write_a: assert property (@(posedge clk) en |->
    p.a == d && u.a == d && lp.a == d && lu.a == d && v.bits[1] == d);
  write_b: assert property (@(posedge clk) load |->
    p.b == p.a && u.b == u.a && lp.b == lp.a && lu.b == lu.a &&
    v.bits[0] == v.bits[1]);
  hold_a: assert property (@(posedge clk) 1 |=> en ||
    (p.a == $past(p.a) && u.a == $past(u.a) && lp.a == $past(lp.a) &&
     lu.a == $past(lu.a) && v.bits[1] == $past(v.bits[1])));
  hold_b: assert property (@(posedge clk) 1 |=> load ||
    (p.b == $past(p.b) && u.b == $past(u.b) && lp.b == $past(lp.b) &&
     lu.b == $past(lu.b) && v.bits[0] == $past(v.bits[0])));
  stale: assert property (@(posedge clk) en && load |-> p.b != d);
endmodule
