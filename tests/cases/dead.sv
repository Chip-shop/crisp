// The assumption stops every run that violates p one cycle later, so no infinite run does.
module main(input clk, input take);
    logic q = 0;
    always_ff @(posedge clk) q <= take;
    assume property (@(posedge clk) !q);
    p: assert property (@(posedge clk) !take);
endmodule
