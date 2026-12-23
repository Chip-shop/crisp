// Spec 47 composed proofs. p_goal is not k-inductive on its own: the step
// starts from a state with a != b. The lemma p_same (a == b) is 1-inductive
// and makes p_goal immediate. a and b are read by p_goal directly.
module compose(input logic clk, input logic rst);
    logic [3:0] a, b;
    always_ff @(posedge clk)
        if (rst) begin
            a <= 4'd0;
            b <= 4'd0;
        end else begin
            a <= a + 4'd1;
            b <= b + 4'd1;
        end
    p_same: assert property (@(posedge clk) disable iff (rst) a == b);
    p_goal: assert property (@(posedge clk) disable iff (rst) a == 4'd3 |-> b == 4'd3);
    // Only the lemma shows that this never triggers.
    p_never: assert property (@(posedge clk) disable iff (rst) a == 4'd3 && b == 4'd4 |-> a == b);
    p_other: assert property (@(posedge clk) disable iff (rst) b <= 4'd15);
endmodule
