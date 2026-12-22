// Earliest failure requires (clk,rst) = 00,10,00,01,00,10.
// The pulse clears r between samples. The last NBA sets it again.
module main(input bit clk, rst);
  bit r = 1, seen = 0, fell = 0, released = 0, taken = 0;
  wire gate = clk && seen;
  wire copy = r;
  initial assume (!clk && !rst);
  always @(posedge clk or posedge rst)
    if (rst) r <= 0; else r <= 1;
  always @(posedge clk) begin
    assume (!rst && (!seen || released));
    seen <= 1;
  end
  always @(negedge clk) fell <= 1;
  always @(posedge rst) assume (fell && !clk);
  always @(negedge rst) released <= 1;
  always @(posedge gate) taken <= 1;
  sampled: assert property (@(posedge clk) !clk && copy);
endmodule
