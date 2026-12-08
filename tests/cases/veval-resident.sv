// Spec 52: three local checks on one landing, so one hardware key, under a
// clamp: a proof, a proof with an antecedent (vacuity), and a local
// counterexample (its VCD).
module resident_child(input clk, input [3:0] x);
    p_bound: assert property (@(posedge clk) x != 4'hf);
    p_full: assert property (@(posedge clk) x == 4'd5 |-> x != 4'he);
    p_three: assert property (@(posedge clk) x != 4'd3);
endmodule

module resident_top(input clk, input [3:0] a);
    wire [3:0] c = a > 4'd5 ? 4'd5 : a;
    resident_child u_child(.clk(clk), .x(c));
endmodule
