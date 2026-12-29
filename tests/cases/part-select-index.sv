// Three tables whose element at an index is that index. A bank is read at a one-bit part-select of a counter,
// a table with a signed range at a signed part-select, and a memory at a part-select narrower than its address.
module part_select_index(input logic clk, rst);
  wire [1:0][3:0][3:0] bank = 32'h7654_3210;
  wire [-2:1][3:0] around = 16'h2301;
  logic [3:0] mem [0:7];
  for (genvar k = 0; k < 8; k++) assign mem[k] = k;
  logic [2:0] row;
  always_ff @(posedge clk) row <= rst ? 3'd0 : row + 3'd1;
  wire [3:0] head = bank[row[2 +: 1]][row[1:0]];
  wire [3:0] wrap = around[$signed(row[0 +: 2])];
  wire [3:0] slot = mem[row[1 +: 2]];
  p_head: assert property (@(posedge clk) head == {1'b0, row});
  p_wrap: assert property (@(posedge clk) wrap == {2'b00, row[1:0]});
  p_slot: assert property (@(posedge clk) slot == {2'b00, row[2:1]});
  p_bug: assert property (@(posedge clk) !rst |-> head != 4'd5);
  // The slang frontend does not lower a capture after an unbounded repetition. A task that checks this
  // property reads the design with native EBMC.
  property capture;
    logic [2:0] v;
    @(posedge clk) (rst ##1 !rst [*1:$] ##1 (!rst, v = row)) |-> head == {1'b0, v};
  endproperty
  later: assert property (capture);
endmodule
