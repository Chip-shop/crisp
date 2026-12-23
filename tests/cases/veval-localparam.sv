// Only W, INV and T can be overridden (1800-2017 6.20.1): a local spec that
// overrides DEPTH, L or B is no legal SystemVerilog. The overrides of INV and T
// must stay: with their defaults, p_inv and p_type hold.
module localparam_child #(parameter W = 2, localparam int DEPTH = W * 2, parameter bit INV = 0, parameter type T = logic)
                         (input clk, input [W-1:0] x, input T d);
    localparam L = W - 1;
    parameter B = 2;  // local: the module has a nonempty parameter port list
    T q;
    logic inverted;
    always_ff @(posedge clk) begin
        q <= d;
        inverted <= INV;
    end
    // W == 4: the legitimate override survives (the default is 2).
    p_child: assert property (@(posedge clk) x[L] == x[W-1] && B == 2 && W == 4 && DEPTH == 8);
    p_inv: assert property (@(posedge clk) 1'b1 |=> !inverted);
    p_type: assert property (@(posedge clk) 1'b1 |=> q <= 1);
endmodule

module localparam_top(input clk, input [3:0] a);
    localparam_child #(.W(4), .INV(1), .T(logic [3:0])) u_child(.clk(clk), .x(a), .d(a));
endmodule
