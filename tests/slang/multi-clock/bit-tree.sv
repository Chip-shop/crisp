module main(input bit clk, a, b, c);
  wire [2:0] tree;
  assign tree[0] = tree[1] || tree[2];
  assign tree[1] = a && b;
`ifdef CYCLE
  assign tree[2] = tree[0];
`else
  assign tree[2] = c;
`endif
  root: assert property (@(posedge clk) tree[0] == ((a && b) || c));
  wrong: assert property (@(posedge clk) tree[0] == c);
endmodule
