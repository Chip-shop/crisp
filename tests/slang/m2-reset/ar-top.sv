// A child property reads the register of its sibling in either instance order.
// Its $past has no value in the first cycle.
`ifndef CHILD_LAST
module child(input clk, rst, a, output reg b);
  always_ff @(posedge clk or posedge rst) if (rst) b <= 0; else b <= a;
endmodule
`endif
module sibling(input clk, a, b);
  p: assert property(@(posedge clk) b |-> $past(a));
  next: assert property(@(posedge clk) 1 |=> b |-> $past(a));
endmodule
module main(input clk, rst, a);
  wire b;
`ifdef SIBLING
`ifdef CHILD_LAST
  sibling s(.clk(clk), .a(a), .b(b));
`endif
`endif
  child c(.clk(clk), .rst(rst), .a(a), .b(b));
`ifdef SIBLING
`ifndef CHILD_LAST
  sibling s(.clk(clk), .a(a), .b(b));
`endif
`else
  p: assert property(@(posedge clk) b |-> $past(a));
`endif
endmodule
`ifdef CHILD_LAST
module child(input clk, rst, a, output reg b);
  always_ff @(posedge clk or posedge rst) if (rst) b <= 0; else b <= a;
endmodule
`endif
