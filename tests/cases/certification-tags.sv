module tags(input bit clk);
  // The counter reaches 60 after 60 transitions, beyond the default
  // witness budget of 48 transitions.
  logic [7:0] counter = 0;
  always @(posedge clk) counter <= counter + 1;
  deep: assert property (@(posedge clk) counter != 60);
endmodule
