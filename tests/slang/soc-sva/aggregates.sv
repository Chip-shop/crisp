// Packed and unpacked aggregates of the OpenTitan, Ibex and CVA6 sources
module child(input clk, input en, input [7:0] d, input [1:0] i, input [2:0] j);
  typedef struct packed { logic a; logic [2:0] b; } t_t;
  parameter int W = 8;
  typedef logic [3:0] nibble_t;
  t_t s, c;
  logic [1:0][3:0] m, k;
  assign s = d[3:0], c = ~s, m = d, k = ~m;
  t_t [7:0] tab;
  t_t [0:7] up;
  logic [15:0] four, down, fill;
  logic [7:0] two;
  assign tab = 32'h76543210, up = 32'h01234567;
  assign four = tab[i * 4 +: 4], down = tab[j -: 4], two = up[j +: 2];
  assign fill = en ? 16'h1234 : '{default: d[0]};
  nibble_t [(W/4)-1:0] pair;
  struct packed { logic v; logic [2:0] w; } [1:0] anon;
  assign pair = d, anon = d;
  logic q;
  always_ff @(posedge clk) q <= en;
  logic [7:0] x [2], y [2], z [2];
  assign x = '{d, 8'd1}, y = '{8'd2, d}, z = en ? x : y;
  complement: assert property (@(posedge clk) c == ~d[3:0] && k == ~d);
  slice_up: assert property (@(posedge clk) i < 2 |-> four == (i == 0 ? 16'h3210 : 16'h7654));
  slice_down: assert property (@(posedge clk) j == 5 |-> down == 16'h5432);
  slice_left: assert property (@(posedge clk) j == 3 |-> two == 8'h34);
  slice_edge: assert property (@(posedge clk) j == 1 |-> down[15:8] == 8'h10);
  pattern: assert property (@(posedge clk) fill == (en ? 16'h1234 : {16{d[0]}}));
  records: assert property (@(posedge clk) pair[1] == d[7:4] && anon[1].w == d[6:4] && anon[0].v == d[3]);
  arrays: assert property (@(posedge clk) z[0] == (en ? d : 2) && z[1] == (en ? 1 : d));
  power: assert property (@(posedge clk) 2 ** d == (d < 32 ? 32'd1 << d : 0));
  wrong_outside: assert property (@(posedge clk) i == 2 |-> four == 0);
  wrong_edge: assert property (@(posedge clk) j == 7 |-> two == 8'h70);
  wrong_array: assert property (@(posedge clk) z[0] == d);
  wrong_power: assert property (@(posedge clk) 2 ** d != 16);
endmodule
module main(input clk, input en, input [7:0] d, input [1:0] i, input [2:0] j); child c(.*); endmodule
