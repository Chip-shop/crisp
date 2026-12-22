module main(input bit clk);
  bit q = 0;
  always @(posedge clk) begin
    q = 1;
    sampled: assert property (q);
    current: assert (q);
    if (q) begin
      guarded: assert property (q);
    end
    later: assert property (1 |=> q);
  end
endmodule
