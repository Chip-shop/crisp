module guarded_child(input bit clk, input bit blocked, input bit value);
  bit seen;
  always_ff @(posedge clk) seen <= blocked ? value : seen;
endmodule

module main(
  input logic clk,
  input logic blocked,
  input logic value,
  input logic flag
);
  guarded_child u_dut(.clk(clk), .blocked(blocked), .value(value));

  idle: assume property (@(posedge clk) always !blocked);

  boolean_arrow: assert property (@(posedge clk)
    always ((blocked) implies (value)));

  property p_captured;
    bit [0:0] saved;
    (blocked, saved = value) |=> value == saved;
  endproperty
  captured: assert property (@(posedge clk) p_captured);

  next_cycle: assert property (@(posedge clk)
    always ((!blocked) or (always [1:1] value)));

  overlap: assert property (@(posedge clk)
    always ((blocked) implies (value)));

  p_refute: assert property (@(posedge clk)
    always (flag or (always [1:1] flag)));
endmodule
