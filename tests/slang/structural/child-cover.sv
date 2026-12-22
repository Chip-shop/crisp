module child(input bit clk, d);
  sequence rise;
    !d ##1 d;
  endsequence
  reach: cover property (@(posedge clk) rise);
  step: cover sequence (@(posedge clk) d ##1 !d);
endmodule
module main(input bit clk, d);
  child u(clk, d);
  child fixed(clk, 1'b0);
endmodule
