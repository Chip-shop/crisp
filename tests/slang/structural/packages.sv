package data;
  parameter int W = 4;
  typedef logic [W-1:0] word_t;
  localparam word_t MASK = 4'h9;
  typedef enum logic [1:0] { IDLE, SEND = 2 } state_t;
  function static word_t encode(input word_t x);
    return x ^ MASK;
  endfunction
endpackage

import data::word_t;
module stage import data::*; (input word_t x, output data::state_t state);
  assign state = encode(x) == 0 ? IDLE : data::SEND;
endmodule

module main(input bit clk, input word_t x);
  import data::MASK;
  data::state_t s;
  stage u(x, s);
  data::word_t a;
  assign a = data::encode(x);
  if (data::W == 4) begin : g
    import data::*;
    word_t b;
    assign b = encode(a);
    roundtrip: assert property (@(posedge clk) b == x);
  end
  check_state: assert property (@(posedge clk)
    s == (x == MASK ? data::IDLE : data::SEND));
  wrong: assert property (@(posedge clk) s == data::IDLE);
endmodule
