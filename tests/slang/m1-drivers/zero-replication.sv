module main(input wire clk, input bit [3:0] a, input bit b);
  localparam int W = 1;
  wire [3:0] diff = a - {{W-1{1'b0}}, b};
  wire [3:0] cat = {{0{a}}, a};
  wire [7:0] twice = {2{{0{b}}, a}};
  p_diff: assert property (@(posedge clk) diff == 4'(a - 4'(b)));
  p_cat: assert property (@(posedge clk) cat == a);
  p_twice: assert property (@(posedge clk) twice == {a, a});
  p_wrong: assert property (@(posedge clk) diff == a);
`ifdef ONLY
  wire [3:0] only = {{0{a}}};
`endif
`ifdef NOLOSS
  // a slang property gap that native decides
  cover property (@(posedge clk) diff == 4'd3);
`endif
endmodule
