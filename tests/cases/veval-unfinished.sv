// p_easy is decided in the instance. The check of p_hard uses up the time, so
// the whole-design run stops before it announces an assertion.
module unfinished_child(input clk, input [31:0] a, b, output easy, hard);
    assign easy = 1;
    assign hard = a * b == b * a;
endmodule

module unfinished_top(input clk, input [31:0] a, b);
    wire easy, hard;
    unfinished_child u_child(.clk(clk), .a(a), .b(b), .easy(easy), .hard(hard));
    p_easy: assert property (@(posedge clk) easy);
    p_hard: assert property (@(posedge clk) hard);
endmodule

// A cover statement is not an assertion, with or without veval.
module cover_top(input clk, input [31:0] a, b);
    wire easy, hard;
    unfinished_child u_child(.clk(clk), .a(a), .b(b), .easy(easy), .hard(hard));
    p_easy: assert property (@(posedge clk) easy);
    c_easy: cover property (@(posedge clk) easy);
endmodule
