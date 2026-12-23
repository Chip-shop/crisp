module main(input bit clk, a, b);
  bit last = 0, older = 0, seen = 0;
  always_ff @(posedge clk) begin
    older <= last;
    last <= a;
    seen <= 1;
  end
  sequence pair; @(posedge clk) a ##[1:2] b; endsequence
  sequence delay; 1'b1 ##1 b; endsequence
  sequence twice; a[*2]; endsequence
  sampled: assert property (@(posedge clk) $sampled(a && b) == (a && b));
  nested: assert property (@(posedge clk) $past($sampled(a)) == last);
  disabled: assert property (@(posedge clk) disable iff ($sampled(last)) !last);
  wrong_disabled: assert property (@(posedge clk) disable iff ($sampled(last)) last);
  range_ok: assert property (@(posedge clk) pair.triggered == ((last || older) && b));
  startup: assert property (@(posedge clk) delay.triggered == (seen && b));
  repeat_ok: assert property (@(posedge clk) twice.triggered == (last && a));
  reached: cover property (@(posedge clk) pair.triggered);
  wrong_start: assert property (@(posedge clk) pair.triggered == (a && b));
  wrong_sample: assert property (@(posedge clk) $sampled(a) == last);
endmodule
