// Exhaustive rows for the two operands. The four mux columns use 0,1,X,Z.
module main(input logic a, b, c);
`define OPS(A,B) {A & B, A | B, A ^ B, A ~^ B, ~A, !A, A && B, A || B, A -> B, A <-> B, \
                  A == B, A != B, A === B, A !== B, A ==? B, A !=? B, A < B, A <= B, A > B, A >= B}
  wire [19:0] ops = `OPS(a,b);
  wire mux = c ? a : b;
`define ROW(A,B,L,C,M) \
    assert (`OPS(A,B) === {L,C}); \
    assert ({1'b0 ? A : B, 1'b1 ? A : B, 1'bx ? A : B, 1'bz ? A : B} === {B,A,M,M}); \
    if (a === A && b === B) begin \
      assert (ops === {L,C}); \
      assert (mux === (c === 1'b0 ? B : c === 1'b1 ? A : M)); \
    end
  initial begin
    `ROW(1'b0, 1'b0, 10'b0001110011, 10'b1010100101, 1'b0)
    `ROW(1'b0, 1'b1, 10'b0110110110, 10'b0101011100, 1'bx)
    `ROW(1'b0, 1'bx, 10'b0xxx110x1x, 10'bxx0110xxxx, 1'bx)
    `ROW(1'b0, 1'bz, 10'b0xxx110x1x, 10'bxx0110xxxx, 1'bx)
    `ROW(1'b1, 1'b0, 10'b0110000100, 10'b0101010011, 1'bx)
    `ROW(1'b1, 1'b1, 10'b1101001111, 10'b1010100101, 1'b1)
    `ROW(1'b1, 1'bx, 10'bx1xx00x1xx, 10'bxx0110xxxx, 1'bx)
    `ROW(1'b1, 1'bz, 10'bx1xx00x1xx, 10'bxx0110xxxx, 1'bx)
    `ROW(1'bx, 1'b0, 10'b0xxxxx0xxx, 10'bxx01xxxxxx, 1'bx)
    `ROW(1'bx, 1'b1, 10'bx1xxxxx11x, 10'bxx01xxxxxx, 1'bx)
    `ROW(1'bx, 1'bx, 10'bxxxxxxxxxx, 10'bxx1010xxxx, 1'bx)
    `ROW(1'bx, 1'bz, 10'bxxxxxxxxxx, 10'bxx0110xxxx, 1'bx)
    `ROW(1'bz, 1'b0, 10'b0xxxxx0xxx, 10'bxx01xxxxxx, 1'bx)
    `ROW(1'bz, 1'b1, 10'bx1xxxxx11x, 10'bxx01xxxxxx, 1'bx)
    `ROW(1'bz, 1'bx, 10'bxxxxxxxxxx, 10'bxx0110xxxx, 1'bx)
    `ROW(1'bz, 1'bz, 10'bxxxxxxxxxx, 10'bxx1010xxxx, 1'bx)
  end
endmodule
