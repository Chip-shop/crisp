module main(input clk, en);
  bit en_q = 0, x = 0, y = 0, z = 0;
  always_ff @(posedge clk) en_q <= en;
  wire g = clk & en_q;
  wire h = clk & !en_q;
  always_ff @(posedge g) begin
    x <= en_q;
    active: assert (en_q);
    sampled: assert property (!clk);
  end
  always_ff @(posedge h) y <= !en_q;
  always_ff @(posedge (clk & en_q)) z <= 1;
  always_comb begin
    same: assert (x == z);
    two: cover (x && y);
  end
  from_nba: cover property (@(posedge g) !en_q);
  from_input: cover property (@(posedge g) en_q);
  falling: cover property (@(negedge h) !clk);
  mutant: assert property (@(posedge g) en_q);
endmodule
