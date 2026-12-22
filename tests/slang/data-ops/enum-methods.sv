module main(input bit clk, input bit [2:0] code, input bit [31:0] n);
  typedef enum bit [2:0] { A = 5, B = 1, C = 6 } state_t;
  state_t s, forward, backward;
  always_comb begin
    s = state_t'(code);
    forward = s.next(n);
    backward = s.prev(n);
  end
  queries: assert property (@(posedge clk)
    s.first() == A && s.last() == C && s.num() == 3);
  wrap: assert property (@(posedge clk)
    s == C |-> s.next() == A && s.prev(4) == B && s.next(0) == C);
  dynamic: assert property (@(posedge clk)
    s == B |-> forward == (n % 3 == 0 ? B : n % 3 == 1 ? C : A) &&
              backward == (n % 3 == 0 ? B : n % 3 == 1 ? A : C));
  invalid: assert property (@(posedge clk)
    code == 7 |-> forward == 0 && backward == 0);
  wrong: assert property (@(posedge clk) s == A |-> s.prev() == B);
endmodule
