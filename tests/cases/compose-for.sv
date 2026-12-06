// Spec 47 rule 7: one obligation per matching instance.
module compose_cell(input logic clk, input logic rst);
    logic [3:0] c;
    always_ff @(posedge clk) c <= rst ? 4'd0 : c + 4'd1;
    p_cell: assert property (@(posedge clk) disable iff (rst) c <= 4'd15);
endmodule

module compose_for(input logic clk, input logic rst);
    compose_cell u0(.clk(clk), .rst(rst));
    compose_cell u1(.clk(clk), .rst(rst));
    p_top: assert property (@(posedge clk) disable iff (rst) u0.c <= 4'd15);
endmodule
