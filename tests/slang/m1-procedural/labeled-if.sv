module main(input bit clk, rst);
  bit first = 1;
  always @(posedge clk) first <= 0;
  always @(posedge clk) begin
    initial_reset: if (first) assume (rst);
    check_reset: if (first) p_reset: assert (rst);
    p_unguarded: assert (rst);
  end
endmodule
