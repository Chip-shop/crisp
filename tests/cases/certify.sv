// certify on: two cells with a cut between them. An index past the last lane reads an arbitrary value, which the
// circuit of each obligation must read in the same way as the design.
module certify_cell(input logic clk, rst, en_i, input logic [1:0] sel_i, output logic [3:0] count_o, lane_o);
    logic [3:0] count_q, lane_q [3];
    assign count_o = count_q;
    assign lane_o = lane_q[sel_i];
    always_ff @(posedge clk)
        if (rst) begin
            count_q <= '0;
            lane_q <= '{default: '0};
        end else begin
            if (en_i && count_q < 4'd8) count_q <= count_q + 4'd1;
            lane_q <= '{count_q, lane_q[0], lane_q[1]};
        end
    p_cell: assert property (@(posedge clk) disable iff (rst) count_o <= 4'd8 && (sel_i == 2'd3 || lane_o <= 4'd8));
endmodule

module certify(input logic clk, rst, en_i, input logic [1:0] sel_i);
    logic [3:0] count [2], lane [2], even_q;
    logic [23:0] left_q, right_q;
    certify_cell u0(.clk, .rst, .en_i, .sel_i, .count_o(count[0]), .lane_o(lane[0]));
    certify_cell u1(.clk, .rst, .en_i(count[0] == 4'd8), .sel_i, .count_o(count[1]), .lane_o(lane[1]));
    always_ff @(posedge clk) even_q <= rst ? 4'd0 : even_q + 4'd2;
    // Proved from the cells alone.
    p_sum: assert property (@(posedge clk) disable iff (rst) sel_i != 2'd3 |-> 5'(lane[0]) + lane[1] <= 5'd16);
    // Not k-inductive for small k: 3 is followed by 5.
    p_even: assert property (@(posedge clk) disable iff (rst) even_q != 4'd5);
    // Two copies of a hash: easy once all their nets are known to be equal.
    always_ff @(posedge clk) left_q <= rst ? 24'd3 : (left_q ^ (left_q << 5)) + (left_q >> 3) + 24'(sel_i);
    always_ff @(posedge clk) right_q <= rst ? 24'd3 : (right_q ^ (right_q << 5)) + (right_q >> 3) + 24'(sel_i);
    p_twin: assert property (@(posedge clk) disable iff (rst) left_q[23] == right_q[23]);
    // Refuted after two cycles.
    p_low: assert property (@(posedge clk) disable iff (rst) count[0] < 4'd2);
endmodule
