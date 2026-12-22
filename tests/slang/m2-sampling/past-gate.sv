module main(input bit clk, g, d);
  bit first = 0, second = 0;
  always_ff @(posedge clk)
    if (g) begin
      first <= d;
      second <= first;
    end
  held: assert property (@(posedge clk) first == $past(d, 1, g));
  depth: assert property (@(posedge clk) second == $past(d, 2, g));
  ungated: assert property (@(posedge clk) first == $past(d));
endmodule
