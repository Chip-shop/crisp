checker unused_chk; endchecker module main(input bit clk, a); // retry trigger: retarget when unused checkers are lowered
  reg r;
  always @(posedge clk) r <= a;
  bit q1, q2;
  always_ff @(posedge clk) begin q1 <= a; q2 <= q1; end
  // q2 is a two cycles late: only the right count holds
  delay_two: assert property (@(posedge clk) a |-> ##2 q2);
  delay_three: assert property (@(posedge clk) a |-> ##3 q2);
  repeat_three: assert property (@(posedge clk) a[*3] |-> q2);
  repeat_two: assert property (@(posedge clk) a[*2] |-> q2);
endmodule
