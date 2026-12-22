typedef enum logic [3:0] { LA = 4'hA } el_t;

module child #(
  parameter bit [3:0] PB = 8'hAB,
  parameter bit [7:0] P8 = 8'hAB,
  parameter PU = 8'hAB
) (input bit clk, output bit [7:0] o);
  assign o = PB + P8 + PU;
endmodule

module main #(
  parameter int P = 1
) (
  input bit clk,
  output bit [3:0] o_narrow,
  output bit [7:0] o_same,
  output bit signed [7:0] o_signed,
  output bit [3:0] o_dec,
  output bit [7:0] o_logic,
  output bit [3:0] o_dir,
  output bit [7:0] o_chain,
  output bit [3:0] o_fn,
  output bit [7:0] o_fs,
  output bit [3:0] o_ln,
  output bit [7:0] o_misc
);
  function automatic bit [7:0] f();
    return 8'hAB;
  endfunction

  localparam bit [7:0] S = 8'hAB;
  localparam bit [3:0] V = S;
  localparam bit [7:0] W = S;
  localparam bit signed [7:0] T = S;
  localparam bit [11:0] WID = S;
  localparam logic [7:0] L = S;
  localparam bit [3:0] VP = P;
  localparam bit [31:0] B32 = P;
  localparam int IP = P;
  localparam integer JP = P;
  localparam bit [3:0] D = 8'hAB;
  localparam bit [3:0] DIR_DEC = 1;
  localparam bit [7:0] C1 = S;
  localparam bit [3:0] C2 = C1;
  localparam bit [7:0] C3 = C2;
  localparam U_NONE = 8'hAB;
  localparam [7:0] U_RANGE = 8'hAB;
  localparam U5 = 5;
  localparam integer I5 = 5;
  localparam int N5 = 5;
  localparam el_t EL = LA;
  localparam bit [7:0] WIDE_LA = LA;
  localparam bit [3:0] F_NARROW = f();
  localparam bit [7:0] F_SAME = f();
  localparam logic [3:0] LN = 8'hxA;
  localparam bit [3:0] BN = 8'hxA;

  wire [7:0] o1, o2;
  child #(.PB(4'h5), .P8(S), .PU(4'h5)) c1(.clk(clk), .o(o1));
  child #(.PB(8'h35), .P8(4'h5), .PU(S)) c2(.clk(clk), .o(o2));

  assign o_narrow = V;
  assign o_same = W;
  assign o_signed = T;
  assign o_dec = VP;
  assign o_logic = L;
  assign o_dir = D;
  assign o_chain = C3;
  assign o_fn = F_NARROW;
  assign o_fs = F_SAME;
  assign o_ln = LN;
  assign o_misc = o1 + o2 + WID[7:0] + B32[7:0] + IP[7:0] + JP[7:0] + DIR_DEC +
                  U_NONE + U_RANGE + U5[7:0] + I5[7:0] + N5[7:0] + EL +
                  WIDE_LA + BN;

  p_vals: assert property (
    @(posedge clk)
    o_narrow == 4'hB && o_same == 8'hAB && o_signed == 8'shAB &&
    o_dec == 4'd1 && o_logic == 8'hAB && o_dir == 4'hB && o_chain == 8'd11 &&
    o_fn == 4'hB && o_fs == 8'hAB && o_ln == 4'hA && BN == 4'hA
  );
endmodule
