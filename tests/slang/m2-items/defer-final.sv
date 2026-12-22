module main(input wire a, b);
  guard: assume final (a);
  safe: assert final (a);
  bad: assert final (b);
endmodule
