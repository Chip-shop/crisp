module main(input wire clk, rst);
  default disable iff (rst);
  always @(posedge clk) begin
    inherited: assert property (!rst);
    overridden: assert property (disable iff (1'b0) !rst);
    immediate: assert(!rst);
  end
endmodule
