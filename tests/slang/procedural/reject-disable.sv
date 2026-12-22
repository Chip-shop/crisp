module cross_process(input bit clk, output bit q);
  always @(posedge clk) begin : other
    q <= !q;
  end
  always @(posedge clk) disable other;
endmodule
