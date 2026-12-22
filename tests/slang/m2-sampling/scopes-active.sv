module main(input wire clk, d);
  default disable iff (1'b1);
  before_gen: assert property (@(posedge clk) d);
  if (1) begin : outer
    inherited: assert property (@(posedge clk) d);
    explicit_false: assert property (@(posedge clk) disable iff (1'b0) d);
  end
  if (1) begin : local_default
    default disable iff (1'b0);
    local_p: assert property (@(posedge clk) d);
  end
  if (1) begin : sibling
    inherited: assert property (@(posedge clk) d);
  end
  after_gen: assert property (@(posedge clk) d);
endmodule
