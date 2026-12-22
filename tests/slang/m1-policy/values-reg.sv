module main(input wire clk);
`ifdef CONSTSEQ
  (* anyconst, anyseq *) reg [3:0] x;
`elsif SEQCONST
  (* anyseq, anyconst *) reg [3:0] x;
`elsif ONE
  (* anyseq = 1 *) reg [3:0] x;
`elsif BOTH_ZERO
  (* anyseq = 0, anyconst = 0 *) reg [3:0] x;
`elsif SIZED
  (* anyconst = 1'b1 *) reg [3:0] x;
`else
  (* anyconst = 1 *) reg [3:0] x;
`endif
  bit valid = 0;
  bit [3:0] prev = 0;
  always @(posedge clk) begin valid <= 1; prev <= x; end
  free: assert property (@(posedge clk) x != 4'd5);
  stable: assert property (@(posedge clk) !valid || x == prev);
endmodule
