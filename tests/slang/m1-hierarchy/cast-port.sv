module child(input logic [5:0] a, output logic [5:0] y);
  assign y = a;
endmodule
module main(input bit clk);
  typedef logic [2:0] word_t;
  logic [5:0] y;
`ifdef UNKNOWN
  typedef enum logic [1:0] {Idle = 0} state_t;
  state_t state;
  assign state = state_t'('z);
  is_idle: assert property (@(posedge clk) state == Idle);
  nonzero: assert property (@(posedge clk) y != 0);
  child u((* async *) .a({2{word_t'('x)}}), .y(y));
`else
  child u((* async *) .a({2{word_t'('1)}}), .y(y));
`endif
  fill: assert property (@(posedge clk) y == 6'h3f);
  wrong: assert property (@(posedge clk) y == 6'h03);
endmodule
