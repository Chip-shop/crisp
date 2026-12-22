parameter int UW = 6;

module main #(
  parameter int MW = 6
) (input bit clk, input bit d);
  typedef enum logic [5:0] {
    LA = 6'h00,
    LB = 6'h01
  } lit_t;
  typedef enum logic [MW-1:0] {
    MA = 6'h02,
    MB = 6'h03
  } mod_t;
  typedef enum logic [UW-1:0] {
    UA = 6'h04,
    UB = 6'h05
  } unit_t;

  lit_t l;
  mod_t m;
  unit_t u;
  assign l = d ? LB : LA;
  assign m = d ? MB : MA;
  assign u = d ? UB : UA;

  p_ok: assert property (
    @(posedge clk)
    (d ? l == LB : l == LA) && (d ? m == MB : m == MA) && (d ? u == UB : u == UA)
  );
endmodule
