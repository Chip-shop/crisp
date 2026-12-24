// Each iteration of an immediate assertion has its own property
module main(input [3:0] a, input [3:0] b);
  always_comb
    for(int i = 0; i < 4; i++)
      if(a[i]) begin
        some: assert (a != 0);
        wrong: assert (i != 2 || !b[i]);
`ifdef ASSUME
        limit: assume (b[i]);
`endif
      end
endmodule
