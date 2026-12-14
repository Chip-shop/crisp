module child(input logic a, output logic y);
    assign y = a;
endmodule

module frontend_slang(input logic clk, input logic rst, input logic en);
    logic [3:0] count = 4'd0;
    logic unused_y;
    child u_child(.y(unused_y));
    always_ff @(posedge clk) begin
        if (rst) count <= 4'd0;
        else if (en && count < 4'd5) count <= count + 4'd1;
    end
    p_bound: assert property (@(posedge clk) count <= 4'd5);
    p_never_two: assert property (@(posedge clk) count != 4'd2);
endmodule
