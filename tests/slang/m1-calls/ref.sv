module main(input bit clk, input bit [3:0] data);
  typedef struct packed { bit [3:0] v; bit flag; } pair_t;
  function automatic bit [3:0] bump(ref bit [3:0] x);
    x = x + 1;
    return x;
  endfunction
  function automatic bit read_flag(const ref pair_t p);
    return p.flag;
  endfunction
  task automatic update(ref pair_t p, const ref bit [3:0] x);
    p.v = x;
    p.flag = ^x;
  endtask

  bit [3:0] a, b;
  pair_t pair;
  always_comb begin
    a = data;
    b = bump(a);
    pair = '0;
    update(pair, b);
  end
  increment: assert property (@(posedge clk) a == data + 4'd1 && b == a);
  copied: assert property (@(posedge clk) pair.v == a && read_flag(pair) == ^a);
  wrong: assert property (@(posedge clk) pair.v == data);
endmodule
