// A packed struct field typed by a compilation-unit alias keeps the alias's
// direction and four-state tag: q.f[7] is the LSB; a committed X is not zero.
`ifdef BIT
typedef bit [4:7] f_t;
`else
typedef logic [4:7] f_t;
`endif
typedef struct packed { f_t f; bit [3:0] g; } s_t;
module main(input bit clk);
  s_t q, s;
  assign q = {4'b0001, 4'b0000};
  initial s = 8'h00;
  always @(posedge clk) s.f <= 4'bxxxx;
  lsb: assert property (@(posedge clk) q.f[7] == 1'b1);
  zero: assert property (@(posedge clk) s.f == 4'b0000);
endmodule
