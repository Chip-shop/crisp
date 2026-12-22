module main(input bit A, B, rst, drive);
  tri bus;
  bufif1 (bus, 1'b0, drive);
  assign bus = drive ? 1'b1 : 1'bz;
  logic q = 1'b1;
  bit captured, sampled, cleared;
  initial assume (!A && !B && !rst && drive);
  always_ff @(posedge A or posedge rst)
    if (rst) q <= 1'b0;
    else q <= bus;
  always @(posedge A) begin
    assume (!captured && drive);
    captured <= 1;
  end
  always @(posedge B) sampled <= 1;
  always @(posedge rst) cleared <= 1;

`ifdef SIMULTANEOUS
  always_comb assume (A == B && !rst && drive);
  together: assert property (@(posedge A) 1 |-> @(posedge B)
    q === 1'b1 && bus === 1'bx);
  before_nba: cover property (@(posedge B) q === 1'b1 && bus === 1'bx);
`else
  always_comb begin
    assume (captured || drive);
    assume (!B || (captured && !drive && !rst));
    assume (!rst || (sampled && !A && !B && !cleared));
    assume (!sampled || !drive);
  end
  // Force a settled release slot before the first B sample.
  bit released;
  always @(negedge A) begin
    assume (!drive);
    released <= 1;
  end
  always @(posedge B) assume (released && (!sampled || cleared));
  always_comb assume (!released || !drive);
  conflict: assert property (@(posedge A) bus === 1'bx);
  transfer: assert property (@(posedge A) 1 |=> @(posedge B)
    q === 1'bx && bus === 1'bz);
  history: assert property (@(posedge B) cleared |->
    q === 1'b0 && $past(q) === 1'bx && $past(bus) === 1'bz);
  tri cancel;
  assign cancel = rst;
  assign cancel = 1'bz;
  idle_abort: assert property (@(posedge B) disable iff(cancel)
    !sampled |=> q === 1'bx);
  reached: cover property (@(posedge B) cleared && q === 1'b0 &&
    $past(q) === 1'bx && $past(bus) === 1'bz);
  mutant: assert property (@(posedge B) !sampled |=> q === 1'bx);
`endif
endmodule
