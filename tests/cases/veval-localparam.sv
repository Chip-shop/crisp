// The child's body parameters are local (1800-2017 6.20.1), so its local spec must not override them.
module localparam_child #(parameter W = 2) (input clk, input [W-1:0] x);
    localparam L = W - 1;
    parameter B = 2;  // local: the module has a nonempty parameter port list
    // W == 4: the legitimate override survives (the default is 2).
    p_child: assert property (@(posedge clk) x[L] == x[W-1] && B == 2 && W == 4);
endmodule

module localparam_top(input clk, input [3:0] a);
    localparam_child #(.W(4)) u_child(.clk(clk), .x(a));
endmodule
