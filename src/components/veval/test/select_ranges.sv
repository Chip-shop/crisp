// Selects over packed arrays and vectors with an offset or an ascending range.
// The product declares plain vector ports [W-1:0]; aggregate ports keep their
// declared ranges. Each boundary property holds; its product must print the
// same elements (a wrong in-range element makes EBMC refute it).
module select_dut(
    input logic clk,
    input logic [2:1][3:0] packed_down,
    input logic [1:2][3:0] packed_up,
    input logic [1:0][2:5] packed_inner,
    input logic [4:2] vector_offset,
    input logic [0:3] vector_up,
    input logic l,
    input logic [2:0] j,
    input logic [1:0] k,
    output logic [3:0] a, b, h,
    output logic c, d, e, f, g
);
    assign a = packed_down[2];
    assign b = packed_up[2];
    assign h = packed_down[{1'b0, l} + 2'd1];
    assign g = packed_inner[0][3];
    assign c = vector_offset[3];
    assign d = vector_up[1];
    assign e = vector_offset[j];
    assign f = vector_up[k];
endmodule

module select_boundary(
    input logic clk,
    input logic [2:1][3:0] packed_down,
    input logic [1:2][3:0] packed_up,
    input logic [1:0][2:5] packed_inner,
    input logic [4:2] vector_offset,
    input logic [0:3] vector_up,
    input logic l,
    input logic [2:0] j,
    input logic [1:0] k
);
    logic [3:0] a, b, h;
    logic c, d, e, f, g;
    select_dut dut(.*);
    packed_down_element: assert property (@(posedge clk) a == packed_down[2]);
    packed_up_element: assert property (@(posedge clk) b == packed_up[2]);
    packed_down_variable: assert property (@(posedge clk) h == packed_down[{1'b0, l} + 2'd1]);
    packed_inner_bit: assert property (@(posedge clk) g == packed_inner[0][3]);
    vector_offset_bit: assert property (@(posedge clk) c == vector_offset[3]);
    vector_up_bit: assert property (@(posedge clk) d == vector_up[1]);
    vector_offset_variable: assert property (@(posedge clk) e == vector_offset[j]);
    vector_up_variable: assert property (@(posedge clk) f == vector_up[k]);
endmodule
