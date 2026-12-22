// A continuous and a procedural assignment to the variable v are illegal (1800-2017 6.5). EBMC's native front end accepts
// the design, so veval lowers it; slang rejects it in the landing's EBMC run, which then fails.
module drivers_child(input clk, input x);
    logic v;
    assign v = x;
    initial v = 1'b0;
    p_child: assert property (@(posedge clk) v == x);
endmodule

module drivers_top(input clk, input a);
    drivers_child u_child(.clk(clk), .x(a));
endmodule
