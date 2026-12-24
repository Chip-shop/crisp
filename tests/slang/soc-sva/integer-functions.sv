// Functions that return the predefined integer types
module main(input clk, input [15:0] d);
  function automatic shortint unsigned half(input [15:0] x);
    return x + 16'd1;
  endfunction
  function automatic shortint signed_half(input [15:0] x);
    return x;
  endfunction
  function automatic byte unsigned low(input [15:0] x);
    return x;
  endfunction
  function automatic int word(input [15:0] x);
    return signed_half(x);
  endfunction
  function automatic longint unsigned wide(input [15:0] x);
    return {48'd1, x};
  endfunction
  function automatic integer four(input [15:0] x);
    return -1;
  endfunction
  default clocking @(posedge clk); endclocking
  wrap: assert property (half(d) == 16'(d + 1));
  widened: assert property (32'(half(d)) <= 32'hffff);
  sign: assert property (d[15] |-> signed_half(d) < 0);
  extended: assert property (word(d) == {{16{d[15]}}, d});
  truncated: assert property (low(d) == d[7:0]);
  high: assert property (wide(d) >> 16 == 1);
  minus: assert property (four(d) < 0);
  wrong_wrap: assert property (half(d) == 17'(d) + 17'd1);
  wrong_sign: assert property (signed_half(d) >= 0);
  wrong_unsigned: assert property (half(d) < 16'h8000);
  wrong_extended: assert property (word(d) == {16'd0, d});
  wrong_truncated: assert property (low(d) == d);
endmodule
