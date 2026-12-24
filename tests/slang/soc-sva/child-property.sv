// Properties below the top, as in the OpenTitan and Ibex macros
package p;
  typedef enum logic [1:0] {IDLE, RUN, DONE} state_t;
endpackage
module child #(parameter int N = 2)(input clk, rst_n, input logic req, input [1:0] i);
  import p::*;
  state_t st;
  logic [2:0] mem;
  always_ff @(posedge clk or negedge rst_n)
    if(!rst_n) st <= IDLE;
    else case(st)
      IDLE: if(req) st <= RUN;
      RUN: st <= DONE;
      default: st <= IDLE;
    endcase
  assign mem = {3{req}};
  legal: assert property (@(posedge clk) disable iff (!rst_n) 1 |=> st inside {IDLE, RUN, DONE});
  steps: assert property (@(posedge clk) disable iff (!rst_n) st == RUN |-> ##(N/2) st == DONE);
  stable: assert property (@(posedge clk) disable iff (!rst_n) st == IDLE && !req |=> $stable(st));
  dynamic: assert property (@(posedge clk) disable iff (!rst_n) i < 3 |-> mem[i] == req);
  wrong_inside: assert property (@(posedge clk) disable iff (!rst_n) st inside {IDLE, [RUN:RUN]});
  wrong_outside: assert property (@(posedge clk) disable iff (!rst_n) mem[i] == req);
  wrong_cold: assert property (@(posedge clk) $stable(st));
endmodule
module main(input clk, rst_n, input logic req, input [1:0] i);
  child c(.*);
endmodule
