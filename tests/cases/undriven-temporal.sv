module undriven_temporal(input bit clk);
  wire en;
  wire [1:0] fresh;
  wire [1:0] partial;
  assign partial[0] = 1'b0;
  reg previous;
  reg [1:0] previous_fresh;
  bit valid = 0;
  always @(posedge clk) begin
    previous <= en;
    previous_fresh <= fresh;
    valid <= 1;
  end
  p_stable: assert property (@(posedge clk) !valid || en == previous);
  p_fresh_stable: assert property (@(posedge clk) !valid || fresh == previous_fresh);
  p_always_zero: assert property (@(posedge clk) !en);
  p_always_one: assert property (@(posedge clk) en);
endmodule

module undriven_temporal_pin(inout wire pin);
endmodule

module undriven_temporal_inout(output wire observed);
  wire bus;
  undriven_temporal_pin child(bus);
  assign observed = bus;
endmodule
