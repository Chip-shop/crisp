module child(input bit clk, rn, d, output bit [3:0] q, output bit ready);
  localparam bit [3:0] RESET = 4'ha;
  always_ff @(negedge rn or posedge clk)
    if (!rn) begin q <= RESET; ready <= 0; end
    else begin q[0] <= d; ready <= q[1]; end
endmodule

module main(input bit clk, rn, d);
  bit [3:0] q;
  bit ready;
  child u(clk, rn, d, q, ready);
  now: assert property (@(posedge clk) !rn |-> q == 10 && !ready);
  release_q: assert property (@(posedge clk) !rn |=> q == 10 && !ready);
  data: assert property (@(posedge clk) rn ##1 rn |-> q[0] == $past(d));
endmodule
