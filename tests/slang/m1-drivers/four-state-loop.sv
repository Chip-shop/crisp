module main(input bit clk, input logic [7:0] d);
  logic [3:0] a [3:2];
  logic [3:0] b [0:1];
  always_comb begin
    for (int i = 0; i < 4; i++) begin
      a[3][i] = d[i];
      a[2][i] = d[i+4];
    end
    // An invalid bit in the first word must not update its neighbor.
    for (int j = 4; j < 5; j++) a[3][j] = 1;
  end
  for (genvar j = 0; j < 2; j++) begin
    always_comb b[j] = a[j+2];
  end
  wire [7:0] joined = {{0{1'b1}},b[0],b[1]};
  order: assert property (@(posedge clk) joined === d);
  wrong: assert property (@(posedge clk) {b[1],b[0]} === d);
endmodule
