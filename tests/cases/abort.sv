// BMC cannot decide p_live, whose abort is over a liveness property. That says
// nothing about p_zero.
module abort_top(input clk, a, b, c);
    reg q = 0;
    always @(posedge clk) q <= 0;
    p_zero: assert property (@(posedge clk) a |-> !q);
    p_live: assert property (@(posedge clk) accept_on (c) (a |-> s_eventually b));
endmodule
