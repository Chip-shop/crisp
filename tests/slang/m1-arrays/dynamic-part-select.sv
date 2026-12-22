module main(input bit clk, input bit signed [7:0] i, input bit b,
            input bit [7:4] d, input bit [4:7] a, input bit [1:0] x);
  bit [7:4] du, dd;
  bit [4:7] au, ad;
  always_comb begin
    du = d;
    dd = d;
    au = a;
    ad = a;
    du[i +: 2] = x;
    dd[i -: 2] = x;
    au[i +: 2] = x;
    ad[i -: 2] = x;
  end

  bit [7:4] q;
  always_ff @(posedge clk) q[i +: 2] <= x;
  nba: assert property (@(posedge clk) i == 5 |=> q[6:5] == $past(x));

  read_d: assert property (@(posedge clk) d[i +: 2] == {d[i+1], d[i]});
  read_a: assert property (@(posedge clk) a[i -: 2] == {a[i-1], a[i]});
  read_b: assert property (@(posedge clk) d[b +: 2] == 0);
  write_du: assert property (@(posedge clk) i == 5 |-> du == {d[7], x, d[4]});
  write_ad: assert property (@(posedge clk) i == 6 |-> ad == {a[4], x, a[7]});
  write_dd: assert property (@(posedge clk) i == 4 |-> dd == {d[7:5], x[1]});
  write_au: assert property (@(posedge clk) i == 7 |-> au == {a[4:6], x[1]});
  outside: assert property (@(posedge clk) (i < 3 || i > 8) |->
    du == d && dd == d && au == a && ad == a);
  bad_read: assert property (@(posedge clk) i == 5 |-> a[i +: 2] == a[4:5]);
  bad_write: assert property (@(posedge clk) i == 7 |-> dd == d);
endmodule
