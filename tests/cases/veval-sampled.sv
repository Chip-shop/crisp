// $sampled in a disable condition reads the value before the clock edge (1800-2017 16.12), also in the local spec.
module sampled_child(input clk, output bit busy);
    always_ff @(posedge clk) busy <= !busy;
endmodule

module sampled_top(input clk, output bit busy);
    sampled_child u_child(.clk(clk), .busy(busy));
    p_ok: assert property (@(posedge clk) disable iff ($sampled(busy)) !busy);
    p_wrong: assert property (@(posedge clk) disable iff ($sampled(busy)) busy);
endmodule
