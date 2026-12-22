// First rises coincide. The sampled target is false on that B and
// true on the next. At bound 1 all strict attempts are still pending.
module coincidence(input bit A, B);
  bit seen = 0;
  initial assume (!A && !B);
  always @(posedge A) begin
    assume (B && !seen);
    seen <= 1;
  end
  always @(posedge B) assume (seen || A);
  always_comb assume (!A || !seen);
  launched: cover property (@(posedge A) !seen);
  inc: assert property (@(posedge A) 1 |-> @(posedge B) seen);
  strict: assert property (@(posedge A) 1 |=> @(posedge B) seen);
  now: assert property (@(posedge A) 1 ##0 @(posedge B) seen);
  later: assert property (@(posedge A) 1 ##1 @(posedge B) seen);
  first_only: cover sequence (@(posedge A) 1 ##0 @(posedge B) seen);
  completed: cover sequence (@(posedge A) 1 ##1 @(posedge B) seen);
  required: assert property (@(posedge A) seen ##1 @(posedge B) 1);
  vacuous: assert property (@(posedge A) seen |=> @(posedge B) !seen);
  no_hit: cover property (@(posedge A) seen |=> @(posedge B) 1);
endmodule

module overlap(input bit A, B);
  bit [2:0] launches = 0, targets = 0;
  initial assume (!A && !B);
  always @(posedge A) launches <= launches + 1;
  always @(posedge B) assume (launches != 0);
  always @(posedge B) targets <= targets + 1;
  // The first B accepts both strictly earlier launches.
  twice: cover sequence (@(posedge A) launches == 0 ##1 launches == 1
                         ##1 @(posedge B) launches == 2 && targets == 0);
  // A, A+B, B within five slots. The old wait passes at A+B.
  // The fresh wait must survive and fail at the second B.
  old_hit: cover sequence (@(posedge A) launches == 0 ##1 @(posedge B)
                           launches == 1 && targets == 0);
  new_hit: cover sequence (@(posedge A) targets == 0 ##1 @(posedge B)
                           targets == 1);
  second: assert property (@(posedge A) targets == 0 |=> @(posedge B)
                           targets == 0);
  local_delay: cover sequence (@(posedge A) launches == 0 ##2 launches == 2);
  delayed: assert property (@(posedge A) launches == 0 ##2 launches == 2
                            |-> @(posedge B) launches >= 2);
endmodule

module constrained(input bit A, B, d);
  env: assume property (@(posedge A) 1 |=> @(posedge B) d);
  obey: assert property (@(posedge A) 1 ##1 @(posedge B) d);
  hit: cover sequence (@(posedge A) 1 ##1 @(posedge B) d && A);
  // A is sampled low at every governing event, but can be high at B.
  sync_ok: assert property (@(posedge A) sync_reject_on(A) (1 |=> @(posedge B) d));
  async_fail: assert property (@(posedge A) reject_on(A) (1 |=> @(posedge B) d));
  function automatic bit low(input bit x);
    low = !x;
  endfunction
  next_a: assert property (@(posedge A) 1 |-> ##1 low(A));
endmodule
