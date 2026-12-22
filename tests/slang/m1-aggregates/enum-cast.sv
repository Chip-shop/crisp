module main(input wire clk, input bit en);
  typedef enum { A = 1, B = 2 } enum_t;
  wire [3:0] nibble = ((4'hA));

  plain: assert property (@(posedge clk) ((1)) == 1);
  sized: assert property (@(posedge clk) nibble == 4'hA);
  first: assert property (@(posedge clk) A == enum_t'(1));
  second: assert property (@(posedge clk) B == enum_t'(((2))));
  distinct: assert property (@(posedge clk) A != enum_t'(2));
  wrong: assert property (@(posedge clk) !en || A != enum_t'(1));
endmodule
