// Cycle counts in a product are plain numbers (spec 25): Slang refuses ##32'sb1.
module delay_child(input logic clk, a, output logic b, c);
  initial b = 0;
  initial c = 0;
  always_ff @(posedge clk) begin
    b <= a;
    c <= b;
  end
endmodule
module delay_top(input logic clk, a, output logic b, c);
  delay_child u_child(.clk, .a, .b, .c);
  p_delay: assert property (@(posedge clk) a |-> ##2 c);
  p_range: assert property (@(posedge clk) a |-> ##[1:2] c);
  p_ahead: assert property (@(posedge clk) a ##1 a |-> ##1 b && c);
  p_repeat: assert property (@(posedge clk) a [*2] |=> b && c);
  p_always: assert property (@(posedge clk) a && b |=> always [0:1] c);
endmodule
