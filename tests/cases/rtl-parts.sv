// A part-select wider than its vector reads x outside the vector. Only the
// high part of q has an asynchronous reset: the reset leaves the low part.
module parts(input clk, input rst_n, input [1:0] x, input i, input [3:0] d);
    wire [3:0] up = x[i +: 4];
    reg [3:0] q;
    always @(posedge clk or negedge rst_n)
        if (!rst_n) q[3:2] <= 2'b00;
        else q[3:2] <= d[3:2];
    always @(posedge clk) q[1:0] <= d[1:0];
    p_inside: assert property (@(posedge clk) i == 0 |-> up[1:0] == x);
    p_outside: assert property (@(posedge clk) i == 1 |-> up[3:1] == 3'b000);
    p_reset: assert property (@(posedge clk) !rst_n |-> q[3:2] == 2'b00);
    p_store: assert property (@(posedge clk) 1 |=> q[1:0] == $past(d[1:0]));
    p_free: assert property (@(posedge clk) !rst_n |-> q[1:0] == 2'b00);
endmodule
