module child(input bit clk, a, b);
  property hold;
    bit saved;
    @(posedge clk) (a, saved = b) |=> b == saved;
  endproperty
  p: assert property (hold);
endmodule
module main(input bit clk, a, b);
  child steady(.clk(clk), .a(a), .b(1'b1));
  child free(.clk(clk), .a(a), .b(b));
endmodule
