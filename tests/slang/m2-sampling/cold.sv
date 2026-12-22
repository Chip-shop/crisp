module main(input bit clk, a);
  bit [2:0] count = 3'd5;
  bit first = 1;
  always_ff @(posedge clk) begin
    count <= count + 3'd1;
    first <= 0;
  end
  initial_value: assert property (@(posedge clk) !first ||
    ($past(count) == 5 && $past(!a) && $past(count + 3'd2) == 7));
  edges: assert property (@(posedge clk) !first ||
    ($stable(count) && !$changed(count) && !$rose(count) && !$fell(count)));
  zero: assert property (@(posedge clk) !first || $past(count, 2) == 0);
  changed: assert property (@(posedge clk) !first || $changed(count));
endmodule
