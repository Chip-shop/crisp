// 'count' also advances on the rising edge of 'rst', so it can lead 'ticks'.
`ifdef FF
`define PROCESS always_ff
`else
`define PROCESS always
`endif
module main(input clk, input rst, input d);
  reg q = 0;
  reg [1:0] count = 0, ticks = 0;
  always @(posedge clk) ticks <= ticks + 1;
`ifdef UPDATE
  `PROCESS @(posedge clk or posedge rst)
    if(rst) count <= count + 1; else count <= count;
  reg [1:0] resets = 0;
  always @(posedge clk) if(rst) resets <= resets + 1;
  always_comb same: assert(count == resets);
`else
  `PROCESS @(posedge clk or posedge rst) begin
    if(rst) q <= 0; else q <= d;
    count <= count + 1;
  end
  always_comb same: assert(count == ticks);
`endif
endmodule
