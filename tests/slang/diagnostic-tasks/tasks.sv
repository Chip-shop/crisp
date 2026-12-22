module ignored(input bit clk);
  bit first = 1;
  bit [3:0] n = 0, m = 0;
  always @(posedge clk) begin
    if (first) begin
      $info("count %d", n++);
      $warning("count %d", m++);
    end
    first <= 0;
  end
  p: assert property (@(posedge clk) !first |-> n == 1 && m == 1);
endmodule

module selected(input bit clk);
  bit [2:0] step = 0;
  always @(posedge clk) begin
    step <= step + 1'b1;
    if (step == 1) $warning("first");
    if (step == 2) $error("second");
  end
endmodule

module effects(input bit clk);
  bit [3:0] n = 0, m = 0;
  always @(posedge clk) $info("%d %d", n++, m++);
endmodule
