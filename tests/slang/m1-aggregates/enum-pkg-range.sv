package p;
  parameter int W = 6;
endpackage

typedef enum logic [p::W-1:0] {
  UA = 6'h00,
  UB = 6'h01,
  UC = 6'h2A
} u_op_t;

module main(input bit clk, input bit d, output u_op_t uo, output logic [5:0] y);
  typedef enum logic [p::W-1:0] {
    MA = 6'h00,
    MB = 6'h01
  } m_op_t;
  typedef enum bit [0:p::W-1] {
    AA = 6'h02,
    AB = 6'h03
  } asc_t;
  typedef enum logic signed [p::W-1:0] {
    SN = 6'sh3e,
    SP = 6'sd2
  } sgn_t;
  typedef enum logic [p::W+1:2] {
    OA = 6'h04,
    OB = 6'h05
  } off_t;

  m_op_t m;
  asc_t a;
  sgn_t s;
  off_t o;

  assign uo = d ? UC : UA;
  assign m = d ? MB : MA;
  assign a = d ? AB : AA;
  assign s = d ? SP : SN;
  assign o = d ? OB : OA;

  always_comb begin
    case(uo)
      UA: y = 6'h10;
      UC: y = 6'h20;
      default: y = 6'h3F;
    endcase
  end

  p_u: assert property (@(posedge clk) d ? (uo == UC && y == 6'h20) : (uo == UA && y == 6'h10));
  p_m: assert property (@(posedge clk) d ? (m == MB) : (m == MA));
  p_a: assert property (@(posedge clk) d ? (a == AB) : (a == AA));
  p_s: assert property (@(posedge clk) d ? (s > 6'sd0) : (s < 6'sd0));
  p_o: assert property (@(posedge clk) d ? (o == OB) : (o == OA));
  p_wrong: assert property (@(posedge clk) m == MA);
endmodule
