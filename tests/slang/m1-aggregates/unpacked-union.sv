module main(input bit clk, input bit [7:0] d);
  typedef union {
    bit [3:0] lo;
    bit [7:0] word;
    struct packed { bit [3:0] hi, low; } halves;
  } data_t;
  data_t u;
  always_comb begin
    u.word = d;
    u.lo = 4'h5;
  end
  alias_ok: assert property (@(posedge clk) u.halves.low == 5 && u.halves.hi == d[7:4]);
  wrong: assert property (@(posedge clk) u.word == d);
endmodule
