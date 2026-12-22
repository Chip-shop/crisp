module any_free(input logic clk);
`ifdef ZERO_CONST
    (* anyconst = 0 *) wire [3:0] x;
`elsif ZERO_SEQ
    (* anyseq = 0 *) wire [3:0] x;
`elsif WIDE_CONST
    (* anyconst = 64'h1_0000_0000 *) wire [3:0] x;
`elsif X_CONST
    (* anyconst = 1'bx *) wire [3:0] x;
`elsif ONE_SEQ
    (* anyseq = 1 *) wire [3:0] x;
`elsif SEQ_CONST
    (* anyseq, anyconst *) wire [3:0] x;
`else
    (* anyconst, anyseq *) wire [3:0] x;
`endif
    reg init = 1'b1;
    reg [3:0] first = 4'd0;
    always @(posedge clk) begin
        init <= 1'b0;
        if (init) first <= x;
    end
    p_stable: assert property (@(posedge clk) !init |-> x == first);
    p_free: assert property (@(posedge clk) x != 4'd5);
endmodule
