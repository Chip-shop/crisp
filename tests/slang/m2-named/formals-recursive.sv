module main(input bit clk, a);
  property again(bit x);
    x |=> again(x);
  endproperty
  bad: assert property (@(posedge clk) again(a));
endmodule
