// Independent registers need one update before their initial values agree.
module main(input bit clk, rst_n, input bit [5:0] d);
  logic signed [5:0] down;
  logic [0:5] up;
  logic [5:0] whole;
  bit seen = 0;
  always @(posedge clk) seen <= 1;
  always @(posedge clk or negedge rst_n)
    if (!rst_n) whole <= 6'b101001; else whole <= d;
  always @(posedge clk or negedge rst_n)
    if (!rst_n) down[2] <= 0; else down[2] <= d[2];
  always @(posedge clk or negedge rst_n)
    if (!rst_n) down[5:3] <= 3'b101; else down[5:3] <= d[5:3];
  always @(posedge clk or negedge rst_n)
    if (!rst_n) down[1:0] <= 2'b01; else down[1:0] <= d[1:0];
  always @(posedge clk or negedge rst_n)
    if (!rst_n) up[0:2] <= 3'b101; else up[0:2] <= d[5:3];
  always @(posedge clk or negedge rst_n)
    if (!rst_n) up[4:5] <= 2'b01; else up[4:5] <= d[1:0];
  always @(posedge clk or negedge rst_n)
    if (!rst_n) up[3] <= 0; else up[3] <= d[2];

  same: assert property (@(posedge clk)
    (seen || !rst_n) |-> down == whole && up == whole);
  negative: assert property (@(posedge clk) !rst_n |-> down < 0);
  wrong: assert property (@(posedge clk) !rst_n |-> up[0] == 0);
endmodule
