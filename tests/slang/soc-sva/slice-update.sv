// Compound assignments to elements, slices and fields
module main(input clk, rst_n, en, input [7:0] d, input [1:0] i);
  typedef struct packed { logic [3:0] hi, lo; } pair_t;
  logic [2:0][7:0] a;
  logic [7:0] u [3], q;
  logic [1:0][3:0] r;
  pair_t s;
  pair_t [1:0] p;
  always_comb begin
    a = '0;
    a[1] = d;
    a[1] ^= 8'h0f;
    a[1][3:0] += 4'd1;
    a[i] |= 8'h80;
  end
  always_comb begin
    u[0] = d; u[0] -= 8'd1;
    u[1] = 1; u[1] <<= 3;
    u[2] = 0;
    s = d; s.lo[2:1] ^= 2'b11;
    p = '0; p[1].hi += 4'(d);
  end
  always @(posedge clk) begin
    q[3:0] = d[3:0];
    q[3:0] += 4'd3;
    q[7:4] = 0;
  end
`ifdef EFFECT
  int n;
  always @(posedge clk) begin n = 0; r[n++] += 4'd1; end
`elsif CONCAT
  always_comb {r[1], r[0]} += 8'd1;
`endif
  default clocking @(posedge clk); endclocking
  slice: assert property (i != 1 |-> a[1] == {d[7:4], ~d[3:0] + 4'd1});
  dynamic: assert property (i < 3 |-> a[i][7]);
  others: assert property (i == 0 |-> a[2] == 0);
  unpacked: assert property (u[0] == 8'(d - 1) && u[1] == 8);
  field: assert property (s == (d ^ 8'h06) && p == {4'(d), 12'h0});
  clocked: assert property (1 |=> q == {4'd0, 4'($past(d[3:0]) + 3)});
  wrong_slice: assert property (i != 1 |-> a[1] == d);
  wrong_carry: assert property (i != 1 |-> a[1] == 8'((d ^ 8'h0f) + 1));
  wrong_dynamic: assert property (a[1][7]);
  wrong_unpacked: assert property (u[0] == d);
  wrong_field: assert property (s == d);
  wrong_clocked: assert property (1 |=> q[3:0] == $past(d[3:0]));
endmodule
