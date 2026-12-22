module variable_count(input bit [3:0] n, output int x);
  always_comb begin
    x = 0;
    repeat (n) x++;
  end
endmodule

module endless(output int x);
  always_comb begin
    x = 0;
    while (1) x++;
  end
endmodule

module dynamic_guard(input bit run, output int x);
  always_comb begin
    x = 0;
    do x++; while (run);
  end
endmodule
