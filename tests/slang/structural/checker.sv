checker sample(input logic clk, input untyped data, input bit q);
  bit valid = 0;
  logic saved;
  always_ff @(posedge clk) begin
    saved <= data;
    valid <= 1;
  end
  always @(posedge clk) begin : checks
    if (valid) immediate: assert (saved == q);
    known: assume (valid || !valid);
    visited: cover (valid);
  end
  captured: assert property (@(posedge clk) valid |-> saved == q);
endchecker

module target(input bit clk, d);
  bit q;
  always_ff @(posedge clk) q <= d;
endmodule

module main(input bit clk, d);
  target a(clk, d);
  target b(clk, !d);
endmodule

bind target sample check_d(clk, d, q);
