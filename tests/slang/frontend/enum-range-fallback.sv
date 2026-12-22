module main(input bit clk, input bit d);
  typedef enum logic [5:0] { A = 7'h7F } wide_t;
  typedef enum logic [5:0] { B = 64 } range_t;
  typedef enum logic [5:0] { C = 6'h3F, D } ovf_t;
  typedef enum logic [5:0] { E = 5'h01 } narrow_t;

  wide_t w;
  range_t r;
  ovf_t o;
  narrow_t n;
  assign w = A;
  assign r = B;
  assign o = d ? D : C;
  assign n = E;

  p_wide: assert property (@(posedge clk) w == 6'h3F);
  p_range: assert property (@(posedge clk) r == 6'h00);
  p_ovf: assert property (@(posedge clk) d ? (o == 6'h00) : (o == 6'h3F));
  p_narrow: assert property (@(posedge clk) n == 6'h01);
  p_wrong: assert property (@(posedge clk) o == C);
endmodule
