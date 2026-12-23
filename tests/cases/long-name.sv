// Names longer than the 255 bytes of a file name; the two properties of the top differ only at the end.
module long_child(input logic clk, x);
    p_low: assert property (@(posedge clk) !x);
endmodule

module long_top(input logic clk, a);
    p_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_a: assert property (@(posedge clk) a);
    p_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_b: assert property (@(posedge clk) !a);
    long_child u_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_long_name_(.clk, .x(a && !a));
endmodule
