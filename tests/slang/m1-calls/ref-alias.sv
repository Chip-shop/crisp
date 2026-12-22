module main(input bit a, output bit q);
  task automatic toggle(ref bit x, const ref bit y);
    x = !x;
    x = y;
  endtask
  always_comb begin
    q = a;
    toggle(q, q);
  end
endmodule
