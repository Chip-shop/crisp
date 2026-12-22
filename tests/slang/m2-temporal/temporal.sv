module main(input bit clk);
  bit [2:0] step = 0;
  bit [2:0] mirror = 0;
  always_ff @(posedge clk) begin
    if(step < 6) step <= step + 1'b1;
    if(mirror != 6) mirror <= 1'b1 + mirror;
  end
  keep: assert property (@(posedge clk) step == mirror && step != 7);
`ifdef TEMP_IMPLIES
  good: assert property (@(posedge clk) step == 0 |-> ((step == 1) implies (step == 0)));
  wrong: assert property (@(posedge clk) step == 0 |-> ((step == 0) implies (step == 1)));
`elsif TEMP_IFF
  good: assert property (@(posedge clk) step == 0 |-> ((step == 0) iff (step < 1)));
  wrong: assert property (@(posedge clk) step == 0 |-> ((step == 0) iff (step == 1)));
`elsif TEMP_NESTED_AND
  good: assert property (@(posedge clk) step == 0 |-> ((nexttime (step == 1)) and (s_nexttime[2] (step == 2))));
  wrong: assert property (@(posedge clk) step == 0 |-> ((nexttime (step == 1)) and (s_nexttime[2] (step != 2))));
`elsif TEMP_NESTED_OR
  good: assert property (@(posedge clk) step == 0 |-> ((nexttime (step != 1)) or (s_nexttime[2] (step == 2))));
  wrong: assert property (@(posedge clk) step == 0 |-> ((nexttime (step != 1)) or (s_nexttime[2] (step != 2))));
`elsif TEMP_IF
  good: assert property (@(posedge clk) step == 0 |-> (if (step == 1) step == 7));
  wrong: assert property (@(posedge clk) step == 0 |-> (if (step == 1) step == 7 else step != 0));
`elsif TEMP_DEFAULT
  good: assert property (@(posedge clk) step == 0 |-> (case (step) default: step == 7; 3'd0: step != 7; endcase));
  wrong: assert property (@(posedge clk) step == 0 |-> (case (step) default: step == 7; 3'd1: step != 7; endcase));
`elsif TEMP_FIRSTCASE
  good: assert property (@(posedge clk) step == 0 |-> (case (step) 3'd0: step != 7; mirror: step == 7; endcase));
  wrong: assert property (@(posedge clk) step == 0 |-> (case (step) 3'd0: step == 7; mirror: step != 7; endcase));
`elsif TEMP_NEXT3
  good: assert property (@(posedge clk) step == 0 |-> (nexttime[3] (step == 3)));
  wrong: assert property (@(posedge clk) step == 0 |-> (nexttime[3] (step != 3)));
`elsif TEMP_SNEXT3
  good: assert property (@(posedge clk) step == 0 |-> (s_nexttime[3] (step == 3)));
  wrong: assert property (@(posedge clk) step == 0 |-> (s_nexttime[3] (step != 3)));
`elsif TEMP_ALWAYS
  good: assert property (@(posedge clk) step == 0 |-> (always[1:3] (step != 4)));
  wrong: assert property (@(posedge clk) step == 0 |-> (always[1:3] (step != 3)));
`elsif TEMP_SALWAYS
  good: assert property (@(posedge clk) step == 0 |-> (s_always[1:3] (step != 4)));
  wrong: assert property (@(posedge clk) step == 0 |-> (s_always[1:3] (step != 3)));
`elsif TEMP_SEVENT
  good: assert property (@(posedge clk) step == 0 |-> (s_eventually[1:3] (step == 3)));
  wrong: assert property (@(posedge clk) step == 0 |-> (s_eventually[1:3] (step == 4)));
`elsif TEMP_NESTED_CASE
  good: assert property (@(posedge clk) step == 0 |-> (case (step) 3'd0: nexttime (step == 1); default: step == 7; endcase));
  wrong: assert property (@(posedge clk) step == 0 |-> (case (step) 3'd0: nexttime (step == 2); default: step != 7; endcase));
`elsif TEMP_SYNC_ACCEPT
  good: assert property (@(posedge clk) step == 0 |-> (sync_accept_on (1) (step == 1)));
  wrong: assert property (@(posedge clk) step == 0 |-> (sync_accept_on (0) (step == 1)));
`elsif TEMP_REJECT
  good: assert property (@(posedge clk) step == 0 |-> (reject_on (0) (step == 0)));
  wrong: assert property (@(posedge clk) step == 0 |-> (reject_on (1) (step == 0)));
`endif
endmodule
