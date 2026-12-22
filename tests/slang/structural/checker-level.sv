checker check_input(input bit d);
  always @(d) assert (d);
endchecker
module main(input bit d);
  check_input c(d);
endmodule
