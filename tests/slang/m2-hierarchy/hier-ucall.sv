module child(input bit clk, a, b);
  function automatic bit pass(bit x); return x; endfunction
  p: assert property (@(posedge clk) a |=> pass(b));
endmodule
module main(input bit clk, a, b);
  child c(.clk(clk), .a(a), .b(b));
endmodule
