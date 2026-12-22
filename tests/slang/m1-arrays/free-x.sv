module main(input bit clk, input bit signed [7:0] i,
            input logic [4:7] v, input logic [3:0] mem [5:4],
            input logic [5:4][3:0] lanes);
  wire b = v[i];
  wire [3:0] word = mem[i];
  wire [3:0] lane = lanes[i];
  wire [1:0] part = v[i +: 2];
  valid: assert property (@(posedge clk) i == 5 |->
    b == v[5] && word == mem[5] && lane == lanes[5] && part == v[5:6]);
  overlap: assert property (@(posedge clk) i == 7 |-> part[1] == v[7]);
  zero: assert property (@(posedge clk) i == -1 |-> b == 0);
  one: assert property (@(posedge clk) i == -1 |-> b == 1);
  word_zero: assert property (@(posedge clk) i == 6 |-> word == 0);
  word_one: assert property (@(posedge clk) i == 6 |-> word == 15);
  lane_zero: assert property (@(posedge clk) i == 6 |-> lane == 0);
  lane_one: assert property (@(posedge clk) i == 6 |-> lane == 15);
  partial: assert property (@(posedge clk) i == 7 |-> part[0] == 0);
endmodule
