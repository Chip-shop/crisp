// Two asynchronous resets of a register on a gated clock. The release of rst1
// is no event, so while the clock is stopped q keeps 1, even if rst2 is high.
module main(input clk, en, rst1, rst2);
  logic enable, q;
  always_latch if(!clk) enable = en;
  wire gated = enable & clk;
  always_ff @(posedge gated or posedge rst1 or posedge rst2)
    if(rst1) q <= 1;
    else if(rst2) q <= 0;
    else q <= 1;
  p: assert property (@(posedge clk)
    (rst1 && rst2 && !en) ##1 (!rst1 && rst2 && !en) ##1
    (!rst1 && !rst2 && !en) |-> !q);
  hold: assert property (@(posedge clk)
    (rst1 && rst2 && !en) ##1 (!rst1 && rst2 && !en) ##1 !rst1 |-> q);
  tick: assert property (@(posedge clk)
    rst1 ##1 (!rst1 && rst2 && en) ##1 !rst1 |-> !q);
  second: assert property (@(posedge clk)
    !rst2 ##1 (!rst1 && rst2) |-> !q);
endmodule
