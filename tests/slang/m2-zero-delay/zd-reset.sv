// A `#0` initial write next to an asynchronous-reset process: both edges are
// top-level inputs, so the write lowers. DRIVEN: the reset input is driven
// inside the design, so its edge is no event origin and the `#0` keeps
// "statement Timed" (the whole design falls back).
module main(input clk, input wire rst, input a);
  reg b, s;
  initial begin
    #0 s = 1'b1;
  end
  always @(posedge clk) s <= s;
  always_ff @(posedge clk or posedge rst) if (rst) b <= 0; else b <= a;
`ifdef DRIVEN
  assign rst = !s;
`endif
  wire os = s;
  one: assert property (@(posedge clk) os == 1'b1);
endmodule
