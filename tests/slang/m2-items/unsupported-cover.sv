module main(input wire clk, en, d);
  keep: assert property (@(posedge clk) en == en);
  always @(posedge clk) begin : samples
    instant: cover (en && d);
    check_both: cover property (en && d);
  end
  seq: cover sequence (@(posedge clk) d);
endmodule
