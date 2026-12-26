// rst1 sets q and takes priority over rst2. When rst1 releases with rst2
// still active, rst2 immediately clears q even while the gate is closed.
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
