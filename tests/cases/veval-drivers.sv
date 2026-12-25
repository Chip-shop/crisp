// No other process may write a variable that always_comb writes (1800-2017 9.2.2.2). EBMC's native front end accepts
// the design, so veval lowers it; slang rejects it in the landing's EBMC run, which then fails.
module drivers_child(input clk, input x);
    logic v;
    always_comb v = x;
    initial v = 1'b0;
    p_child: assert property (@(posedge clk) v == x);
endmodule

module drivers_top(input clk, input a);
    drivers_child u_child(.clk(clk), .x(a));
endmodule
