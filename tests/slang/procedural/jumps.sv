module main(input bit clk, skip, stop, input bit [1:0][0:1] data);
  int f, r, e, w, d, i, j, k, n;
  always_comb begin
    f = 0;
    for (int t = 0; t < 4; t++) begin
      if (skip && t == 0) continue;
      if (stop && t == 2) break;
      f += 1 << t;
    end
    i = 0;
    r = 0;
    repeat (4) begin
      i++;
      if (skip && i == 1) continue;
      if (stop && i == 3) break;
      r += 1 << (i - 1);
    end
    e = 0;
    foreach (data[a,b]) begin
      if (skip && a == 1 && b == 0) continue;
      if (stop && a == 1 && b == 1) break;
      e += 1 << ((1-a)*2 + b);
    end
    j = 0;
    w = 0;
    while (j < 4) begin
      j++;
      if (skip && j == 1) continue;
      if (stop && j == 3) break;
      w += 1 << (j - 1);
    end
    k = 0;
    d = 0;
    do begin
      k++;
      if (skip && k == 1) continue;
      if (stop && k == 3) break;
      d += 1 << (k - 1);
    end while (k < 4);
    n = 0;
    while (n < 4) begin
      n++;
      if (stop) break;
      continue;
      n = 66;
    end
  end
  wire [31:0] expected = (stop ? 3 : 15) - skip;
  counted: assert property (@(posedge clk) f == expected && r == expected);
  dimensions: assert property (@(posedge clk) e == (stop ? 1 : 15) - skip);
  tested: assert property (@(posedge clk) w == expected && d == expected);
  steps: assert property (@(posedge clk)
    i == (stop ? 3 : 4) && j == i && k == i && n == (stop ? 1 : 4));
  fallthrough: assert property (@(posedge clk) f == 15);
  inner_only: assert property (@(posedge clk) !stop || e >= 4);
endmodule
