// The disable conditions that assertion macros write. With a literal free of X
// and Z, === and !== decide as == and != do for every two-valued operand.
module disable_child(input logic clk, rst_ni, input logic [3:0] d);
    p_not: assert property (@(posedge clk) disable iff (!rst_ni) d < 10);
    p_active: assert property (@(posedge clk) disable iff (rst_ni !== '0) d < 10);
    p_macro: assert property (@(posedge clk) disable iff ((!rst_ni) !== '0) d < 10);
    p_bit: assert property (@(posedge clk) disable iff (rst_ni !== 1'b1) d < 10);
    // The polarity stays: this fails in reset.
    p_wrong: assert property (@(posedge clk) disable iff (rst_ni !== 1'b0) d < 5);
    // Still refused: a comparison with X, or outside the disable condition.
    x_literal: assert property (@(posedge clk) disable iff (rst_ni === 1'bx) d < 10);
    x_body: assert property (@(posedge clk) disable iff (!rst_ni) d !== 4'd12);
endmodule

module disable_top(input logic clk, rst_ni, input logic [2:0] i);
    disable_child u_child(.clk(clk), .rst_ni(rst_ni), .d({1'b0, i}));
endmodule
