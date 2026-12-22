module main(input wire clk, input bit x);
  function automatic bit choose(input bit a = 1, input bit b = 0);
    return a ^ b;
  endfunction
  bit y;
  always_comb y = choose(, x);
  check: assert property (@(posedge clk) y == !x && choose(x,) == x);
endmodule
