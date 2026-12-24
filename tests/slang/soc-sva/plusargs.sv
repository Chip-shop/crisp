// $value$plusargs can store any value: there is no command line.
module main(input clk);
  logic [3:0] q;
  logic p;
`ifdef CLOCKED
  always @(posedge clk) $value$plusargs("q=%d", q);
`else
  initial begin
    logic [3:0] v;
    v = 4'd5;
    void'($value$plusargs("v=%d", v));
    q = v;
  end
`endif
  initial begin p = 0; $value$plusargs("p=%b", p); end
  always @(posedge clk) begin q <= q; p <= p; end
  default clocking @(posedge clk); endclocking
  held: assert property (1 |=> q == $past(q) && p == $past(p));
  wrong_default: assert property (q == 5);
  wrong_other: assert property (q != 9);
  wrong_zero: assert property (!p);
endmodule
