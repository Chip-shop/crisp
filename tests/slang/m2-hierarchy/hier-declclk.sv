module child(input bit clka, clkb, a, b);
  property pa; @(posedge clka) a |=> b; endproperty
  property pb; @(posedge clkb) a |=> b; endproperty
  env: assume property (pb);
  p: assert property (pa);
endmodule
module main(input bit clka, clkb, a, b);
  child c(.clka(clka), .clkb(clkb), .a(a), .b(b));
endmodule
