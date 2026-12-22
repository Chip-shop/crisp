module child(input wire clk, input bit d, q);
  check: assert property (@(posedge clk) q == $past(d));
endmodule
module main(input wire clk, other, input bit d);
  bit q;
  always_ff @(posedge other) q <= d;
  child u(clk,d,q);
endmodule
