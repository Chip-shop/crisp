module main(input bit clk, rst_n);
  bit [1:0] count = 0;
`ifdef RESET
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) count <= 0;
    else count <= count + 1;
`else
  always_ff @(posedge clk) count <= count + 1;
`endif
  cycle_two: assert property (@(posedge clk) count != 2);
endmodule
