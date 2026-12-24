`ifndef START
`define START 0
`endif
// certify on: two stages in a ring. Each keeps its output in range only if the output of the other one was.
module circular_stage (input logic clk, rst, en_i, input logic [3:0] in_i, output logic [3:0] out_o);
    always_ff @(posedge clk)
        if (rst) out_o <= 4'd`START;
        else if (en_i) out_o <= in_i == 4'd8 ? 4'd0 : in_i + 4'd1;
    p_range: assert property (@(posedge clk) disable iff (rst) out_o <= 4'd8);
endmodule

module circular (input logic clk, rst, idle_i, input logic [1:0] en_i);
    logic [3:0] left, right;
    circular_stage u0(.clk, .rst, .en_i(en_i[0]), .in_i(right), .out_o(left));
    circular_stage u1(.clk, .rst, .en_i(en_i[1]), .in_i(left), .out_o(right));
    a_idle: assume property (@(posedge clk) idle_i); // shares nothing with the property, but limits its counterexamples
    p_sum: assert property (@(posedge clk) disable iff (rst) 5'(left) + right <= 5'd16);
endmodule
