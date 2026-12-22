module child(input bit clk, a, b);
  restrict property (@(posedge clk) a |=> b);
  p: assert property (@(posedge clk) a |-> a);
endmodule
module main(input bit clk, a, b);
  child c(.clk(clk), .a(a), .b(b));
endmodule
