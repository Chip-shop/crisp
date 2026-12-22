module cast_through #(parameter type T = logic [7:0], parameter bit PASS = 1)
  (input T x, output T y);
  localparam type Alias = T;
  typedef Alias local_t;
  local_t tmp;
  assign tmp = T'(x);
  assign y = PASS ? tmp : T'(0);
endmodule

module nested #(type U = logic [3:0]) (input U x, output U y);
  cast_through #(.T(U)) u(.*);
endmodule

module main(input bit clk, input logic [7:0] d);
  typedef struct packed { logic [2:0] tag; logic data; } packet_t;
  typedef enum logic [1:0] { A, B, C } state_t;

  logic [7:0] wide;
  logic [2:0] narrow;
  packet_t packet, copy;
  state_t state, result;
  assign packet = packet_t'(d[3:0]);
  assign state = d[0] ? B : C;

  cast_through def(d, wide);
  cast_through #(logic [2:0], 0) small_u(d[2:0], narrow);
  nested #(.U(packet_t)) record_u(packet, copy);
  cast_through #(.T(state_t)) enum_u(state, result);
  ints: assert property (@(posedge clk) wide == d && narrow == 0);
  fields: assert property (@(posedge clk) copy.tag == d[3:1] && copy.data == d[0]);
  labels: assert property (@(posedge clk) result == state);
  wrong: assert property (@(posedge clk) result == B);
endmodule
