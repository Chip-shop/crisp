module main(input bit clk);
  bit [2:0] step = 0;
  bit [3:0] last = 0;
  wire [3:0] bus = step == 0 ? 4'd1 : step == 1 ? 4'd5 :
                   step == 2 ? 4'd9 : 4'd3;
  always_ff @(posedge clk) begin
    if (step < 6) step <= step + 1'b1;
    last <= bus;
  end
  property sampled;
    bit [3:0] value = bus;
`ifdef WRONG
    step != 1 || value == 4'd9;
`else
    step != 1 || value == 4'd5;
`endif
  endproperty
  keep: assert property (@(posedge clk) step != 2 || last == 5);
  test_p: assert property (@(posedge clk) sampled);
endmodule
