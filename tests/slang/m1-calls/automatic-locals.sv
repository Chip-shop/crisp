package helpers;
  typedef struct packed { bit en; bit [2:0] mask; } perm_t;
  typedef struct { bit valid; bit [3:0] data; } entry_t;

  function automatic int unsigned count(input int unsigned base, input bit add);
    int unsigned n = base;
    if (add) n++;
    return n;
  endfunction

  function automatic perm_t expand(input bit x);
    perm_t p;
    p = '0;
    p.en = x;
    p.mask[2:1] = 2'b10;
    return p;
  endfunction

  function automatic entry_t entry(input bit x);
    entry_t e;
    e.valid = x;
    e.data = expand(x);
    return e;
  endfunction
endpackage

module main(input bit clk, x, input int unsigned base);
  wire [31:0] a = helpers::count(base, x);
  wire [31:0] b = helpers::count(base, !x);
  helpers::entry_t e;
  assign e = helpers::entry(x);
  fresh: assert property (@(posedge clk) a == base + x && b == base + !x);
  fields: assert property (@(posedge clk) e.valid == x && e.data == {x, 3'b100});
endmodule

module nonlocal_write(input bit clk, x);
  helpers::perm_t p;
  function automatic bit change(input bit v);
    p.mask[1] = v;
    return v;
  endfunction
  always @(posedge clk) assert (change(x));
endmodule

module persistent(input int x, output int y);
  function automatic int accumulate(input int v);
    static int n = 0;
    n = n + v;
    return n;
  endfunction
  assign y = accumulate(x);
endmodule
