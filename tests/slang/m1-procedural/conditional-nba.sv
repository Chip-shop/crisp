module main(input bit clk, en);
  bit q = 1;
  always @(posedge clk) begin
    if (en) q <= 1'b1;
    q = 1'b0;
  end
  correct: assert property (@(posedge clk) !en |=> !q);
  wrong: assert property (@(posedge clk) !en |=> q);
  taken: assert property (@(posedge clk) en |=> q);
endmodule
