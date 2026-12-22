module main(input bit clk, input logic a, input logic [1:0] g);
  logic x;
  bit seen;
  logic [2:0] count = 0;
  initial begin
    if (1'bx) seen = 1;
    while (1'bz) seen = 1;
    skip: assert (!seen);
    if (2'b1x) seen = 1;
    enter: assert (seen);
    for (logic [2:0] i = 0; i < 2 && g; i++)
      count++;
    iterations: assert (count === ((g[0] === 1'b1 || g[1] === 1'b1) ? 3'd2 : 3'd0));
    local_miss: cover (x);
  end
  bad: assert property (@(posedge clk) x);
  antecedent: assert property (@(posedge clk) x |-> !a);
  delayed: assert property (@(posedge clk) x |=> !a);
  matched: assert property (@(posedge clk) 2'b1x |-> !a);
  negate: assert property (@(posedge clk) not x);
  miss: cover property (@(posedge clk) x);
  hit: cover property (@(posedge clk) 2'b1x);
  require_true: assume property (@(posedge clk) a);
  known: assert property (@(posedge clk) a === 1'b1);
endmodule
