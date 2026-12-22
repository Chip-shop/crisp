// An initializer that is not a written constant (a system function call) is
// lowered from slang's evaluated value for the enumerator.
module main(input bit clk, input bit d);
  typedef enum logic [3:0] {LOW = $clog2(4), HIGH = $clog2(4096)} e_t;
  e_t e;
  assign e = d ? HIGH : LOW;
  enc: assert property (@(posedge clk) (e == 4'd12) == d && (e == 4'd2) == !d);
  wrong: assert property (@(posedge clk) e == LOW);
endmodule
