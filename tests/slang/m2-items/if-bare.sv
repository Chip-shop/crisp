module main(input wire clk, en, d);
  bit q;
  always @(posedge clk)
    if (en) assert(d); else q <= 1'b1;
endmodule
