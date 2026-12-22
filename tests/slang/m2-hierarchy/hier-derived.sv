module child(input bit clk, a, b);
  p: assert property (@(posedge clk) a |=> b);
endmodule
module main(input bit clk, en, a, b);
  child c(.clk(clk & en), .a(a), .b(b));
endmodule
