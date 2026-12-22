module main(input wire clk);
  trireg q;
  bit drive = 1;
  bit sampled = 0;
  bit prior;
  assign q = drive ? 1'b0 : 1'bz;
  assign q = drive ? 1'b1 : 1'bz;
  always @(posedge clk) begin
    drive <= 0;
    sampled <= drive;
    prior <= q;
  end
  retained: assert property (@(posedge clk) !sampled || (!drive && q == prior));
  zero: assert property (@(posedge clk) !sampled || !q);
  one: assert property (@(posedge clk) !sampled || q);
endmodule
