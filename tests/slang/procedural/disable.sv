module main(input bit clk, leave, skip, stop);
  int y, z;
  always_comb begin
    y = 1;
    begin : outer
      repeat (2) begin
        y += 2;
        if (leave) disable outer;
        else y += 4;
      end
      y += 8;
    end
    y += 16;

    z = 0;
    for (int i = 0; i < 3; i++) begin
      part: begin
        if (skip && i == 0) continue;
        if (stop && i == 1) break;
        if (leave) disable part;
        z += 1;
      end
      z += 10;
    end
    z += 100;
  end
  nested: assert property (@(posedge clk) y == (leave ? 19 : 37));
  resumed: assert property (@(posedge clk)
    z == 100 + ((stop ? 1 : 3) - skip) * (leave ? 10 : 11));
  no_exit: assert property (@(posedge clk) y == 37);
  skip_suffix: assert property (@(posedge clk) !leave || z == 100);
  bit [3:0] q;
  always_ff @(posedge clk) begin : clocked
    q <= 0;
    for (int i = 0; i < 3; i++) begin
      if (i == 0 && skip) continue;
      if (i == 1 && stop) break;
      if (i == 1 && leave) disable clocked;
      q[i] <= 1;
    end
    q[3] <= 1;
  end
  nba: assert property (@(posedge clk)
    1 |=> q == {$past(!leave || stop), {2{$past(!leave && !stop)}}, $past(!skip)});
endmodule
