module child(input bit clk, a, b);
  property capture;
    bit saved;
    @(posedge clk) (a, saved = b) |=> b == saved;
  endproperty
  captured: assert property (capture);
endmodule
module main(input bit clk, a, b);
  child c(.clk(clk), .a(a), .b(b));
endmodule
