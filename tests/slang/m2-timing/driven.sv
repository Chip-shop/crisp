module main(input wire clk);
  bit [3:0] t = 0;
  always_ff @(posedge clk)
    if (t < 4'd10) t <= t + 4'd1;
  wire start = t == 4'd1;
  wire hit = t == 4'd2;
  wire late = t == 4'd3;
  wire last = t == 4'd4;
  keep: assert property (@(posedge clk) t <= 4'd10);
`ifdef NEXT
  p: assert property (@(posedge clk) start |=> !hit);
  ok: assert property (@(posedge clk) start |=> hit);
`elsif FIXED
  p: assert property (@(posedge clk) start |-> ##2 hit);
  ok: assert property (@(posedge clk) start |-> ##2 late);
`elsif INFIX
  p: assert property (@(posedge clk) start ##1 hit |-> late);
  ok: assert property (@(posedge clk) start ##1 hit |-> hit);
`elsif UNIT
  p: assert property (@(posedge clk) start ##[1:1] hit |-> late);
  ok: assert property (@(posedge clk) start ##[1:1] hit |-> hit);
`elsif RHS
  p: assert property (@(posedge clk) start |-> ##[1:2] last);
  ok: assert property (@(posedge clk) start |-> ##[1:2] late);
`elsif LHS
  p: assert property (@(posedge clk) start ##[1:2] (hit || late) |-> hit);
  ok: assert property (@(posedge clk) start ##[1:2] (hit || late) |-> t <= 4'd3);
`elsif LATE
  p: assert property (@(posedge clk) start ##[1:2] (hit || late) |-> late);
  ok: assert property (@(posedge clk) start ##[1:2] (hit || late) |=> (late || last));
`elsif CHAIN
  p: assert property (@(posedge clk) start ##1 hit ##1 late |=> hit);
  ok: assert property (@(posedge clk) start ##1 hit ##0 hit |=> late);
`elsif NESTED
  p: assert property (@(posedge clk) start |=> hit |=> !late);
  ok: assert property (@(posedge clk) start |=> hit |=> late);
`elsif PENDING
  p: assert property (@(posedge clk) (start || t == 4'd5) |-> ##2 hit);
`elsif PREFIX
  p: assert property (@(posedge clk) ##2 hit);
`elsif PARAM
  localparam integer D = 2;
  p: assert property (@(posedge clk) start |-> ##D hit);
  ok: assert property (@(posedge clk) start |-> ##(D + 1) last);
`elsif VACUOUS
  p: assert property (@(posedge clk) t == 4'd11 |=> start);
`endif
endmodule
