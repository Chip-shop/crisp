module main(input bit clk);
  bit x = 1'b1;
  bit y, z;
  bit [1:0] p = 2'b11;
  initial begin
    y = x;
    x <= 0;
    z = x;
    p[0] = 0;
  end
  correct: assert property (@(posedge clk) y && z && !x && p == 2'b10);
  wrong: assert property (@(posedge clk) !y);
endmodule
