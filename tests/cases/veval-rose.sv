// $rose samples bit 0 (1800-2017 16.9.3). The local spec must not index the scalar rst; VECTOR keeps v[0].
module rose_child(input clk, input bit rst, input bit [3:0] v, output bit rst_rose, output bit v_rose);
    bit rst_q = 1'b0, v_q = 1'b0;
    always_ff @(posedge clk) begin rst_q <= rst; v_q <= v[0]; end
    assign rst_rose = rst && !rst_q;
    assign v_rose = v[0] && !v_q;
endmodule

module rose_top(input clk, input bit rst, input bit [3:0] v, output bit rst_rose, output bit v_rose);
    rose_child u_child(.clk(clk), .rst(rst), .v(v), .rst_rose(rst_rose), .v_rose(v_rose));
`ifdef VECTOR
    p_rose: assert property (@(posedge clk) $rose(v) |-> v_rose);
    p_plain: assert property (@(posedge clk) v_rose |-> v[0]);
`else
    p_rose: assert property (@(posedge clk) $rose(rst) |-> rst_rose);
    p_plain: assert property (@(posedge clk) rst_rose |-> rst);
`endif
endmodule
