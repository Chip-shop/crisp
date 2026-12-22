// The design computes the reference functions itself, so that a product with a
// wrong function body or a wrong element is refuted.
package aggregate_function_pkg;
    typedef logic [3:0] reference_items_t[7:4];

    function automatic logic [3:0] reference_mix(
        input reference_items_t items, input logic [1:0] index
    );
        logic [3:0] acc;
        acc = items[4 + index];
        for (int step = 0; step < 9; step++)
            acc = {acc[2:0], acc[3]} ^ (acc + 4'hd) ^ items[7];
        return acc;
    endfunction

    function automatic reference_items_t reference_pick(
        input reference_items_t primary, input reference_items_t other,
        input logic [1:0] index
    );
        return aggregate_function_pkg::reference_mix(primary, index) == 4'h1 ? other : primary;
    endfunction

    function automatic reference_items_t reference_update(
        input reference_items_t items, input logic [1:0] index
    );
        reference_items_t updated;
        updated = items;
        updated[4 + index] = aggregate_function_pkg::reference_mix(items, index);
        return updated;
    endfunction
endpackage

module aggregate_function_dut(
    input logic clk,
    input logic [3:0] values[7:4],
    input logic [3:0] alternate[7:4],
    input logic [1:0] sel,
    output logic [3:0] result,
    output logic [3:0] mirrored[7:4]
);
    assign result = aggregate_function_pkg::reference_mix(values, sel);
    assign mirrored = aggregate_function_pkg::reference_pick(values, alternate, sel);
endmodule

module aggregate_function_boundary(
    input logic clk,
    input logic [3:0] values[7:4],
    input logic [3:0] alternate[7:4],
    input logic [1:0] sel
);
    logic [3:0] result;
    logic [3:0] mirrored[7:4];
    aggregate_function_dut dut(.*);

    reads_array: assert property (@(posedge clk)
        result == aggregate_function_pkg::reference_mix(values, sel));
    reads_return: assert property (@(posedge clk)
        mirrored == aggregate_function_pkg::reference_pick(values, alternate, sel));
    updates_array: assert property (@(posedge clk)
        mirrored == aggregate_function_pkg::reference_update(values, sel));
endmodule
