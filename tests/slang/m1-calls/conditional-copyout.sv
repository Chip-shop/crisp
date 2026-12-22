module main(input bit clk, sel);
  function automatic bit f(output bit v);
    v = 1;
    return 1;
  endfunction

  bit x, y;
  always @(posedge clk) begin
    x = 0;
    y = sel ? f(x) : 1'b0;
    yes: assert (x == sel && y == sel);
    wrong: assert (x);
    x = 0;
    y = sel ? 1'b0 : f(x);
    no: assert (x == !sel && y == !sel);
    x = 0;
    y = sel && f(x);
    land: assert (x == sel && y == sel);
    x = 0;
    y = sel || f(x);
    lor: assert (x == !sel && y);
    x = 0;
    y = sel & f(x);
    eager: assert (x);
  end
endmodule
