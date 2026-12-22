package helpers;
  function automatic int unused(input int x);
    $finish;
    return x;
  endfunction

  function automatic int divide(input int x, d);
    if (d == 0) begin
      $fatal(1, "zero divisor");
    end
    return x / d;
  endfunction

  function automatic int half(input int x);
    return divide(x, 2);
  endfunction

  function automatic int positive(input int x);
    if (x <= 0) $error("nonpositive value");
    return x;
  endfunction
endpackage

module main(input bit clk, input int x, output int y);
  function automatic int dormant(input int v);
    return helpers::unused(v);
  endfunction
  if (0) assign y = helpers::unused(x);
  assign y = helpers::divide(8, 2) + helpers::positive(1);
  constant_call: assert property (@(posedge clk) y == 5);
  runtime_call: assert property (@(posedge clk) helpers::half(x) == x / 2);
endmodule

module bad(input int x, output int y, z);
  assign y = helpers::divide(x, 2);
  assign z = helpers::divide(7, 0);
endmodule

module uncertain(input int x, output int y);
  assign y = helpers::positive(x);
endmodule
