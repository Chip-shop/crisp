module main(input wire clk, input bit rst, input bit go);
  typedef enum logic {LOOP, DONE} state_t;
`ifdef IMPLICIT
  // implicit values isolate the scalar base from Q1a's initializer widening
  typedef enum bit {ON, OFF} rev_t;
`else
  typedef enum bit {OFF = 1'b1, ON = 1'b0} rev_t;
`endif
  state_t state;
  rev_t r;
  always_ff @(posedge clk)
    if(rst) begin
      state <= LOOP;
      r <= OFF;
    end else begin
      case(state)
        LOOP: if(go) state <= DONE;
        DONE: ;
      endcase
      r <= state == DONE ? ON : OFF;
    end
  p_cmp: assert property (@(posedge clk) state == LOOP || state == DONE);
  p_val: assert property (@(posedge clk) DONE == 1'b1 && ON == 1'b0 && OFF == 1'b1);
  p_track: assert property (@(posedge clk) disable iff (rst) state == DONE |=> r == ON);
  p_wrong: assert property (@(posedge clk) disable iff (rst) state == LOOP);
`ifdef NOLOSS
  // a slang property gap that native decides
  cover property (@(posedge clk) state == DONE);
`endif
endmodule
