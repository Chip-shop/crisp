// A requester with four credits in front of a pipelined memory. Only the
// pointers and the credit counter matter to p_credit; the data does not.
module pdr_cone(input logic clk, rst_n, req_i, answer_i, pop_i, input logic [31:0] data_i,
                output logic [31:0] data_o);
    logic [31:0] queue_q [8], buf_q [4];
    logic [2:0] head_q, tail_q, cnt_q;
    logic [1:0] rd_q, wr_q;
    wire req = req_i && cnt_q < 3'd4;
    wire resp = answer_i && head_q != tail_q;
    logic [2:0] fill_q;
    wire pop = pop_i && fill_q != 3'd0;

    assign data_o = buf_q[rd_q];

    always_ff @(posedge clk or negedge rst_n)
        if (!rst_n) begin
            {head_q, tail_q, cnt_q, fill_q, rd_q, wr_q} <= '0;
        end else begin
            tail_q <= tail_q + 3'(req);
            head_q <= head_q + 3'(resp);
            cnt_q <= cnt_q + 3'(req) - 3'(pop);
            fill_q <= fill_q + 3'(resp) - 3'(pop);
            wr_q <= wr_q + 2'(resp);
            rd_q <= rd_q + 2'(pop);
        end
    always_ff @(posedge clk) begin
        if (req) queue_q[tail_q] <= data_i;
        if (resp) buf_q[wr_q] <= ~queue_q[head_q];
    end

    // No response arrives at a full buffer.
    p_credit: assert property (@(posedge clk) disable iff (!rst_n) resp |-> fill_q < 3'd4);
    // Refuted: the memory can hold four requests.
    p_three: assert property (@(posedge clk) disable iff (!rst_n) tail_q - head_q != 3'd4);
endmodule
