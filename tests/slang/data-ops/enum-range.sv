module main(input bit clk, input bit [7:0] x, input bit signed [2:0] y);
  typedef enum { A[4], B[1:3] = 10, C[3:1], LAST } label_t;
  typedef enum logic signed [3:0] { N[2] = -2, Z, P } code_t;
  label_t label;
  code_t code, extended;
  assign label = label_t'(x);
  assign code = code_t'(x);
  assign extended = code_t'(y);
  values: assert property (@(posedge clk)
    A0 == 0 && A3 == 3 && B1 == 10 && B3 == 12 && C3 == 13 && C1 == 15 && LAST == 16);
  order: assert property (@(posedge clk)
    label.num() == 11 && label.first() == A0 && label.last() == LAST && B3.next() == C3);
  decode: assert property (@(posedge clk) (label == B2) == (x == 11));
  narrow: assert property (@(posedge clk) (code == N1) == (x[3:0] == 15));
  sign_ext: assert property (@(posedge clk) extended == y && (extended < Z) == y[2]);
  wrong: assert property (@(posedge clk) label != C2);
  wrong_cast: assert property (@(posedge clk) code != N0);
endmodule
