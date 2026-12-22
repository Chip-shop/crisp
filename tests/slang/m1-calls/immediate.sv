module main(input bit clk, input bit [3:0] x);
  function automatic bit nonnegative(input bit [3:0] value);
    return $signed(value) >= 4'sd0;
  endfunction

  function automatic bit both();
    bit ok;
    ok = 1;
    for (int i = 0; i < 2; i++)
      ok &= nonnegative(x >> i);
    both = ok;
  endfunction

  always @(posedge clk) begin
    premise: assume ($signed(x) >= 4'sd0);
    p_helper: assert (both());
    p_wrong: assert (nonnegative(~x));
  end
endmodule

module writes(input bit clk);
  bit state;
  function automatic bit change();
    state = 1;
    change = state;
  endfunction
  function automatic bit wrapper();
    return change();
  endfunction
  always @(posedge clk) assert (wrapper());
endmodule

module copyout(input bit clk);
  bit state;
  function automatic bit change(output bit v);
    v = 1;
    return v;
  endfunction
  always @(posedge clk) assert (change(state));
endmodule

module recursive(input bit clk);
  function automatic bit f(input bit x);
    if (x) return f(0); else return 1;
  endfunction
  always @(posedge clk) assert (f(1));
endmodule

module random_call(input bit clk);
  always @(posedge clk) assert ($random);
endmodule

module argument(input bit clk);
  bit state;
  function automatic bit f(input bit x);
    return x;
  endfunction
  always @(posedge clk) assert (f(state++));
endmodule

module persistent(input bit clk);
  function automatic bit f();
    static bit state;
    state = 1;
    return state;
  endfunction
  always @(posedge clk) assert (f());
endmodule
