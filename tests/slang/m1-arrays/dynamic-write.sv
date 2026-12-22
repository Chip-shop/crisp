module main(input bit clk, input bit signed [5:0] i, input bit d);
  logic [7:4] q;
  logic [7:4] comb;
  always_ff @(posedge clk) q[i] <= d;
  always_comb begin
    comb = 0;
    comb[i] = d;
  end
  update: assert property (@(posedge clk) i == 5 |=> q[5] == $past(d));
  hold: assert property (@(posedge clk) (i < 4 || i > 7) |=> q == $past(q));
  decode: assert property (@(posedge clk) comb == (d && i >= 4 && i <= 7 ? (4'b1 << (i-4)) : 0));
endmodule
