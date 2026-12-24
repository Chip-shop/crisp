// A read after a blocking store sees the new value, even with an
// asynchronous reset.
module main(input clk, rst_n, input [3:0] d, output logic [3:0] q, r);
  always @(posedge clk or negedge rst_n)
    if(!rst_n) begin q <= 0; r <= 0; end
    else begin
      q = d;
      r <= q;
    end
  wrong: assert property (@(posedge clk) rst_n ##1 rst_n |-> r == $past(q));
endmodule
