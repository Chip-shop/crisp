// An ignored attribute next to a property slang cannot lower: the whole design
// still falls back to native, as before such attributes were ignored, so no
// native verdict is lost.
(* keep *) module child(input bit clk, input logic a, output logic q);
  always_ff @(posedge clk) q <= a;
endmodule
module main(input bit clk, input logic a);
  logic q;
  child c(.clk(clk), .a(a), .q(q));
  p: assert property (@(posedge clk) a |=> q);
  ok: assert property (@(posedge clk) a == a);
endmodule
