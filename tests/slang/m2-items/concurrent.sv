module main(input wire clk, d);
  always @(posedge clk) begin : blk
    guard: assume property (d);
    p: assert property (d);
    assert property (!d);
  end
endmodule
