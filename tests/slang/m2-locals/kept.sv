module main(input bit clk);
  bit [2:0] step = 0;
  bit [2:0] mirror = 0;
  always_ff @(posedge clk) begin
    if (step < 6) step <= step + 1'b1;
    if (mirror != 6) mirror <= 1'b1 + mirror;
  end
  wire [3:0] bus = step == 0 ? 4'd1 : step == 1 ? 4'd5 :
                   step == 2 ? 4'd9 : step == 3 ? 4'd3 : 4'd14;
  wire start = step == 0;
  wire take = step == 1;
  wire finish = step == 2;
  property sample;
    bit [3:0] saved;
`ifdef PASS_CASE
    start ##1 (take, saved = bus) ##1 finish |=> saved == 4'd5;
`elsif ABSENT
    start ##1 (!take, saved = bus) ##1 finish |=> saved == 4'd9;
`else
    start ##1 (take, saved = bus) ##1 finish |=> saved == 4'd9;
`endif
  endproperty
  keep: assert property (@(posedge clk) step == mirror && step != 7);
  test_p: assert property (@(posedge clk) sample);
endmodule
