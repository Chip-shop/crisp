module child(input bit clk, a);
  logic r;
  always_ff @(posedge clk) r <= a;
  follows: assert property (@(posedge clk) a |=> r == 1'b1);
endmodule
module main(input bit clk, a);
  child c(.clk(clk), .a(a));
endmodule
