module main(input bit clk, input bit [2:1][0:2] p,
            input bit u [1:2][4:3]);
  int r, w, d, once, skipped;
  bit [5:0] packed_order;
  bit [3:0] unpacked_order;
  always_comb begin
    r = 1;
    repeat (0) r = 0;
    repeat (2 + 1) r *= 2;
    w = 0;
    while (w < 4) w++;
    d = 9;
    do d--; while (d > 6);
    once = 0;
    do once++; while (0);

    packed_order = 0;
    foreach (p[i,j])
      packed_order = {packed_order[4:0], p[i][j]};
    unpacked_order = 0;
    foreach (u[i,j])
      unpacked_order = {unpacked_order[2:0], u[i][j]};
    skipped = 0;
    foreach (u[,j]) skipped = skipped * 10 + j;
  end
  counts: assert property (@(posedge clk)
    r == 8 && w == 4 && d == 6 && once == 1);
  packed_indices: assert property (@(posedge clk)
    packed_order == {p[2][0], p[2][1], p[2][2], p[1][0], p[1][1], p[1][2]});
  unpacked_indices: assert property (@(posedge clk)
    unpacked_order == {u[1][4], u[1][3], u[2][4], u[2][3]});
  omitted: assert property (@(posedge clk) skipped == 43);
  pretest: assert property (@(posedge clk) once == 0);
  reversed: assert property (@(posedge clk) packed_order[0] == p[2][0]);
endmodule
