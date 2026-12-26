// A legacy process shows its asynchronous reset value as soon as the reset
// is asserted, like always_ff, and not only after the next clock edge.
module main(input bit clk, rst, input bit [3:0] d, input bit [1:0] w);
  reg q, earlier, seen;
  initial begin q = 1; earlier = 0; seen = 0; end
  always @(posedge clk or posedge rst) if (rst) q <= 0; else q <= 1;
  always @(posedge clk) begin
    earlier <= rst;
    if (rst && !earlier && !q) seen <= 1;
  end
  always_comb unseen: assert (!seen);
  // A concatenation splits the reset value from the most significant bit.
  reg [1:0] upper;
  reg [2:0] lower;
  always_ff @(posedge clk or posedge rst)
    if (rst) {upper, lower} <= 5'b10011;
    else {upper, lower} <= '0;
  cleared: assert property (@(posedge clk) !rst || (!q && upper == 2 && lower == 3));

  // A reset loop gives the same image for every kind of array.
  reg [3:0] up [0:3], down [3:0];
  reg [3:0][3:0] low;
  reg [0:3][3:0] high;
  integer i;
  always @(posedge clk or posedge rst)
    if (rst) begin
      for (i = 0; i < 4; i = i + 1) up[i] <= i + 1;
      for (i = 3; i >= 0; i = i - 1) down[i] <= i + 1;
      for (i = 0; i < 4; i = i + 1) low[i] <= i + 1;
      for (i = 0; i < 4; i = i + 1) high[i] <= i + 1;
    end else begin
      up[w] <= d; down[w] <= d; low[w] <= d; high[w] <= d;
    end
  image: assert property (@(posedge clk) !rst ||
    up[w] == w + 1 && down[w] == w + 1 && low == 16'h4321 && high == 16'h1234);
  wrong: assert property (@(posedge clk) !rst || up[1] != 2);

  // The same image from one always_ff process per element
  reg [0:3][3:0] lanes;
  for (genvar g = 0; g < 4; g++)
    always_ff @(posedge clk or posedge rst)
      if (rst) lanes[g] <= 4'(g + 1); else if (w == g) lanes[g] <= d;
  elements: assert property (@(posedge clk) !rst || lanes == 16'h1234);

`ifdef READ
  // The loop leaves a value in 'i' that would be visible too late.
  always_comb index: assert (i != 4);
`endif
endmodule
