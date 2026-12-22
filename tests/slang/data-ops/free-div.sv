module main(input bit clk, input logic [3:0] d, input logic b);
  wire [3:0] q = 4'd13 / d;
  wire [3:0] r = 4'd13 % d;
  function automatic logic [3:0] divide(input logic [3:0] x);
    return 4'd13 / x;
  endfunction
  exact: assert property (@(posedge clk) d != 0 |->
    q * d + r == 13 && r < d && divide(d) == q);
  scalar: assert property (@(posedge clk) b |-> 1'b1 / b);
  quotient: assert property (@(posedge clk) d == 0 |-> q != 4'd5);
  remainder: assert property (@(posedge clk) d == 0 |-> r != 4'd6);
  separate: assert property (@(posedge clk) d == 0 |-> divide(d) == divide(d));
  single: assert property (@(posedge clk) !b |-> 1'b1 % b);
endmodule
