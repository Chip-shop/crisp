// Each element holds its own index. The index is a part-select at a constant
// position: one bit, signed, and narrower than the address of the memory.
module main(input logic clk, input logic [2:0] row);
  wire [1:0][3:0][3:0] bank = 32'h7654_3210;
  wire [-2:1][3:0] around = 16'h2301;
  logic [3:0] mem [0:7];
  for (genvar k = 0; k < 8; k++) assign mem[k] = k;
  wire [3:0] head = bank[row[2 +: 1]][row[1:0]];
  wire [3:0] wrap = around[$signed(row[0 +: 2])];
  wire [3:0] slot = mem[row[1 +: 2]];
  p_head: assert property (@(posedge clk) head == {1'b0, row});
  p_wrap: assert property (@(posedge clk) wrap == {2'b00, row[1:0]});
  p_slot: assert property (@(posedge clk) slot == {2'b00, row[2:1]});
  bad_head: assert property (@(posedge clk) head != 4'd5);
  bad_wrap: assert property (@(posedge clk) wrap != 4'd2);
  bad_slot: assert property (@(posedge clk) slot != 4'd3);
endmodule
