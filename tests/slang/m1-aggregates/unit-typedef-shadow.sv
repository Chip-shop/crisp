// A module typedef shadows the compilation-unit typedef of the same name: x
// has the module's 8-bit packed struct type, so its upper bits are visible.
typedef bit [3:0] w_t;
module main(input bit clk);
  typedef struct packed { bit [7:0] v; } w_t;
  w_t x;
  assign x.v = 8'hF0;
  wide: assert property (@(posedge clk) x.v == 8'hF0);
endmodule
