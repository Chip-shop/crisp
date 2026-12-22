module child(input logic clk, rst, input logic [7:0] d);
  struct packed {logic [3:0] hi, lo;} q;
  logic [1:0][3:0] lanes;
  assign lanes = q;
  always_ff @(posedge clk or posedge rst)
    if (rst) q <= '0; else q <= d;
endmodule

module main(input logic clk, rst, input logic [7:0] d);
  child u_dut(.clk(clk), .rst(rst), .d(d));
  function automatic logic [7:0] copy(input logic [7:0] a);
    for (int i=0; i<2; i++)
`ifdef PARTIAL
      copy[3:0] = a[i*4+:4];
`else
      copy[i*4+:4] = a[i*4+:4];
`endif
  endfunction
  property observed;
    @(posedge clk) disable iff (rst)
      (u_dut.q.lo == 1)[*2] |-> u_dut.q.hi == $past(d[7:4]);
  endproperty
  good: assert property (observed);
  packed_read: assert property (@(posedge clk) disable iff (rst)
    1'b1 |=> $past(u_dut.q.hi) == copy($past(u_dut.lanes))[7:4]);
  bad: assert property (@(posedge clk) disable iff (rst)
    1'b1 ##1 (u_dut.q.lo == 1)[*0:$] ##1 1'b1
    ##1 (u_dut.q.hi == 0)[*0:$] ##1 1'b1 |-> u_dut.q.hi == 0);
  rising: assert property (@(posedge clk) $rose(rst) |-> u_dut.q.lo == 0);
endmodule
