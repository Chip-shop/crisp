module main(input bit clk, input bit en);
  logic [1:0] bank [3:2];
  always_ff @(posedge clk)
    for (int i = 0; i < 2; i++)
      if (en) bank[3-i][i] <= i == 0 ? 1'bz : 1'b1;
  lanes: assert property (@(posedge clk) en |=> {bank[2],bank[3]} === 4'b1xxz);
  swapped: assert property (@(posedge clk) en |=> {bank[3],bank[2]} === 4'b1xxz);
endmodule
