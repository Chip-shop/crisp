module main(input bit clk, input wire [3:0] d, input bit i);
  wire [7:0] a;
  wire [11:4] b;
  wire [0:7] c;
`ifdef WIDTH
  alias a[3:0] = b[7:5];
`elsif DYNAMIC
  alias a[i] = b[7];
`elsif BAD_DIR
  alias a[0:3] = b[7:4];
`else
  alias a[3:0] = b[9:6] = c[2:5];
  alias a[7] = b[5];
  assign b[9:6] = d;
  assign a[7] = i;
  parts: assert property (@(posedge clk) a[3:0] == d && c[2:5] == d);
  bits: assert property (@(posedge clk) b[5] == i && c[2] == d[3]);
  wrong: assert property (@(posedge clk) c[2] == d[0]);
`endif
endmodule
