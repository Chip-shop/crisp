module main(input bit clk);
  bit [2:0] step = 0;
  bit [2:0] mirror = 0;
  always_ff @(posedge clk) begin
    if (step < 6) step <= step + 1'b1;
    if (mirror != 6) mirror <= 1'b1 + mirror;
  end
  property window;
    bit [2:0] sample;
`ifdef OVERLAP
    (step < 4, sample = step + 3'd2) ##1 1 |=> step == 2 || step != sample;
`elsif EVERY
    (step < 4, sample = step + 3'd2) ##1 1 |=> step == sample;
`elsif LATE
    (step == 1) ##1 (step == 2, sample = step + 3'd2) |=> sample == 3'd3;
`elsif SAME
    (step == 2, sample = step + 3'd2) |-> sample == 3'd4;
`elsif STALE
    (step == 2, sample = step + 3'd2) |-> sample == 3'd3;
`elsif INITIAL
    (step == 0, sample = step + 3'd2) |-> sample == 3'd0;
`elsif WAIT
    (step == 0, sample = step + 3'd2) ##1 1 ##1 1 |-> step == sample;
`else
    (step == 0, sample = step + 3'd2) ##1 1 ##1 1 |=> step == sample;
`endif
  endproperty
  keep: assert property (@(posedge clk) step == mirror && step != 7);
  observe: assert property (@(posedge clk) window());
endmodule
