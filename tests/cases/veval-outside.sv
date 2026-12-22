// The parent drives a variable of the child, which nothing drives in a check of the child alone.
module outside_child(input bit clk);
    bit [2:0] data;
endmodule

module outside_top(input bit clk, input bit [2:0] x);
    outside_child u_child(.clk);
    assign u_child.data = x;
    p_held: assert property (@(posedge clk) 1 |=> u_child.data == $past(u_child.data));
endmodule

// An assertion without a label, and one named like a port of the child.
module label_child(input bit clk, input bit [2:0] x, output bit [2:0] y);
    initial y = 0;
    always_ff @(posedge clk) y <= x & 3'd3;
    assert property (@(posedge clk) y != 3'd7);
endmodule

module label_top(input bit clk, input bit [2:0] data, output bit [2:0] result);
    label_child u_child(.clk, .x(data), .y(result));
    x: assert property (@(posedge clk) result <= 3'd3);
endmodule
