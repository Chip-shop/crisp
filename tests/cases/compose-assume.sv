// The invariant of the cell holds only under the cell's own assumption.
module compose_assume_cell(input logic clk, input logic rst, input logic up, output logic [3:0] n);
    always_ff @(posedge clk)
        if (rst) n <= 4'd0;
        else if (up) n <= n + 4'd1;
    a_room: assume property (@(posedge clk) disable iff (rst) n == 4'd9 |-> !up);
    p_cell: assert property (@(posedge clk) disable iff (rst) n <= 4'd9);
endmodule

module compose_assume(input logic clk, input logic rst, input logic up);
    logic [3:0] n;
    compose_assume_cell u_cell(.*);
    p_goal: assert property (@(posedge clk) disable iff (rst) up |-> n != 4'd12);
endmodule
