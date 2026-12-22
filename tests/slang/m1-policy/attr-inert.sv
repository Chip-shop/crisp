// Attributes native ignores (keep, dont_touch, any other name) on a module, a
// port, an instance, a net and a variable are lowered as if absent.
(* keep *) module child(input wire a, (* dont_touch *) output wire q);
  assign q = a;
endmodule
module main(input bit clk, input wire a);
  (* keep *) wire w = a;
  (* keep = 1, synthesis_off *) reg r;
  wire q;
  (* dont_touch *) child c(.a(w), .q(q));
  initial r = 1'b0;
  always @(posedge clk) r <= w;
  same: assert property (@(posedge clk) w == a);
  low: assert property (@(posedge clk) r == 1'b0);
endmodule
