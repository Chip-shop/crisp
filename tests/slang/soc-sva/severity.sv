// A reachable $error is a check that the relaxed front end reports as omitted.
// Configuration guards that are false leave nothing to report.
module main #(parameter int W = 4)(input clk, input [W-1:0] d, output logic [W-1:0] q);
  always_ff @(posedge clk) begin
    q <= d;
    if(W > 8) $fatal(1, "W = %0d", W);
`ifdef REACHABLE
    if(d == 3) $error("d is 3");
`endif
  end
  initial if(W < 1) begin $error("W"); $finish; end
  function automatic logic low(input [W-1:0] v);
    if(W > 8) $warning("wide");
    return v[0];
  endfunction
  data: assert property (@(posedge clk) 1 |=> q == $past(d)) else $fatal(1, "q");
  bit0: assert property (@(posedge clk) low(d) == d[0]) else begin $error("bit"); $stop; end
  wrong: assert property (@(posedge clk) d != 3) else $fatal;
endmodule
