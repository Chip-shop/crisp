module main(input bit clk, en, i, input bit [1:0] j, input bit [3:0] d,
            input bit [3:0] src [0:1][1:3]);
  bit [3:0] arr [2:0][3:1];
  always @* begin
    if (en) begin
      arr[2:1] = src;
      arr[0][2:1] = src[1][1:2];
    end
    arr[i][j] = d;
  end
  element: assert property (@(posedge clk) j != 0 |-> arr[i][j] == d);
  rows: assert property (@(posedge clk) en |->
    arr[2][3] == src[0][1] && arr[2][1] == src[0][3]);
  slice: assert property (@(posedge clk) en && i |->
    arr[0][2] == src[1][1] && arr[0][1] == src[1][2]);
  held: assert property (@(posedge clk) 1 |=>
    en || !i || arr[0][2] == $past(arr[0][2]));
  wrong: assert property (@(posedge clk) en |-> arr[2][1] == src[0][1]);
endmodule
