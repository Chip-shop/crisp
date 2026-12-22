module main;
`ifdef SEQ
  (* allseq = 0 *) wire x;
`else
  (* allconst = 0 *) wire x;
`endif
endmodule
