module main(input bit clk, sel, input bit [2:0] a, input bit [1:0] b);
  function automatic bit f(output bit v);
    v = 1;
    return 0;
  endfunction

  bit x, y;
  always @(posedge clk) begin
    x = 0;
    y = sel -> f(x);
    imply: assert (x == sel && y == !sel);
    x = 0;
    y = sel <-> f(x);
    eager: assert (x && y == !sel);
  end
  truth: assert property (@(posedge clk) (sel <-> a[0]) == (sel == a[0]));
  vectors: assert property (@(posedge clk) (a <-> b) == ((a != 0) == (b != 0)));
endmodule
