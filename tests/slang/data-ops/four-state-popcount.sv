module main(input bit clk, input logic [7:0] data);
  wire [255:0] bits = {32{data}};
  logic [8:0] count;
  always_comb begin
    count = 0;
    for (int i = 0; i < 256; i++) count += bits[i];
  end
  exact: assert property (@(posedge clk)
    $isunknown(data) ? count === 'x : count == 32 * $countones(data));
endmodule
