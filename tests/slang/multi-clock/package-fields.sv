package bus;
  parameter int W = 4;
  typedef bit [W-1:0] word_t;
  typedef enum logic [1:0] {Read = 2'b01, Write = 2'b10} op_t;
endpackage

module main(input bit clk, input logic [5:0] d);
  import bus::*;
  typedef struct packed {
    bit [bus::W-1:0] mask;
    op_t op;
  } request_t;
  request_t req;
  word_t swapped;
  wire valid;
  assign req = '{mask: valid ? d[5:2] : '0, op: op_t'(d[1:0])};
`ifdef CYCLE
  assign valid = req.mask[0];
`else
  assign valid = req.op inside {Read, Write};
`endif
  always_comb begin
    swapped = 0;
    for (int i = 0; i < 2; i++)
      swapped[2*i+:2] = req.mask[2*(1-i)+:2];
  end
  layout: assert property (@(posedge clk)
    swapped == (valid ? {d[3:2],d[5:4]} : 4'b0));
  opcode: assert property (@(posedge clk) valid == (d[1] ^ d[0]));
  wrong: assert property (@(posedge clk) swapped == d[5:2]);
endmodule
