module main(input bit clk, rst, other, d);
  bit [1:0] q;
  always_ff @(posedge clk or posedge rst)
`ifdef PARTIAL
    if (rst) q[0] <= 0; else q <= 1;
`elsif DUPLICATE
    if (rst) begin q <= 0; q <= 1; end else q <= 1;
`elsif VARIABLE
    if (rst) q <= d; else q <= 1;
`elsif BLOCKING
    if (rst) q = 0; else q <= 1;
`elsif EXTRA
    begin if (rst) q <= 0; else q <= 1; q <= 2; end
`elsif MISSING
    if (rst) q <= 0;
`else
    if (rst) q <= 0; else q <= 1;
`endif
`ifdef SECOND
  bit r;
  always_ff @(posedge clk or posedge other) if (other) r <= 0; else r <= d;
`elsif ESCAPE
  task write_q(); q = 1; endtask
  always @(posedge clk) write_q();
`endif
endmodule
