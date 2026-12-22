module main(input bit clk, input bit [7:0] x);
  typedef logic [2:5] row_t;
  row_t a [3:2];
  bit [7:0] copy;
  localparam int WIDTH = $size(a, 2);
  for (genvar g = $low(a); g <= $high(a); g++) begin : rows
    assign a[g] = x[(g-$low(a))*WIDTH +: WIDTH];
  end
  always_comb begin
    for (int i = $left(a); i >= $right(a); i -= $increment(a))
      copy[(i-$low(a))*$size(row_t) +: $size(row_t)] = a[i];
  end
  bounds: assert property (@(posedge clk)
    $left(a) == 3 && $right(a) == 2 && $low(a,2) == 2 && $high(a,2) == 5);
  shape: assert property (@(posedge clk)
    $dimensions(a) == 2 && $unpacked_dimensions(a) == 1 &&
    $increment(a,2) == -1 && $increment(a) == 1 && $size(a) == 2);
  loop_copy: assert property (@(posedge clk) copy == x);
  wrong: assert property (@(posedge clk) x == $left(row_t));
endmodule
