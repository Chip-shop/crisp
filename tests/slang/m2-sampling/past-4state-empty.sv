// An empty antecedent match: |=> evaluates its consequent at the attempt's first frame, so $past reads
// the cold history and the four-state sample stays rejected.
module main(input wire clk, input logic x);
  cold: assert property (@(posedge clk) 1'b1 [*0] |=> $past(x) == 1'b0);
  flip: assert property (@(posedge clk) 1'b1 [*0] |=> $past(x) == 1'b1);
endmodule
