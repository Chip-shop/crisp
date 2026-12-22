module main(input bit clk, a, b, en, output wand both);
  wor either;
  triand [1:0] masked;
  trior [1:0] combined;
  assign both = a;
  assign both = b;
  buf (either, a), (either, b);
  assign masked = {a, b};
  assign combined = {a, b};
  assign masked = en ? 2'b10 : 2'bzz;
  assign combined = en ? 2'b10 : 2'bzz;

  wand zero;
  wor one;
  assign zero = 1'bx;
  assign zero = 0;
  assign one = 1'bx;
  assign one = 1;
  dominate: assert property (@(posedge clk) !zero && one);
  low: assert property (@(posedge clk) both == (a && b));
  high: assert property (@(posedge clk) either == (a || b));
  mask: assert property (@(posedge clk) masked == {a, b && !en});
  merge: assert property (@(posedge clk) combined == {a || en, b});
  conflict: assert property (@(posedge clk) both == either);
endmodule
