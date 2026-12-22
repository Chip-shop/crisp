module main(input bit clk);
  bit [3:0] count = 4'd14;
  always_ff @(posedge clk) count <= count + 1'b1;
  property updates;
    bit [3:0] x, y;
    (1, x = count, ++x, y = x, x += 4'd2, x--) |=> y == count && x == count + 4'd1;
  endproperty
  property switched;
    bit [3:0] x, y;
    (1, x = count, y = x, x++, x += 4'd2, --x) |=> y == count;
  endproperty
  ordered: assert property (@(posedge clk) updates);
  wrong: assert property (@(posedge clk) switched);
endmodule
