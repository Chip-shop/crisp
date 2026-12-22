module main(input wire clk);
  typedef struct packed { bit [2:0] hi; bit [4:0] lo; } src_t;
  typedef struct packed { bit [4:0] hi; bit [2:0] lo; } dst_t;
  dst_t q;
  always_comb
`ifdef NAMED
    q = src_t'{lo: 5'd6, hi: 3'd5};
`else
    q = src_t'{3'd5, 5'd6};
`endif
  high: assert property (@(posedge clk) q.hi == 5'd20);
  low: assert property (@(posedge clk) q.lo == 3'd6);
endmodule
