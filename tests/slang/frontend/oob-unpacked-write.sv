module main(input bit clk, input bit d);
  bit a [0:1];
  always_ff @(posedge clk) begin a[0] <= d; a[2] <= 1'b1; end
  p: assert property (@(posedge clk) 1 |=> a[0] == $past(d));
endmodule
