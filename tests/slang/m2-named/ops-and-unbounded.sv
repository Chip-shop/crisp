module sub(input logic clk, rst, input logic [3:0] a, b, output logic [3:0] q);
  always_ff @(posedge clk)
    if (rst) q <= 4'd0;
    else q <= a + b;
endmodule

module main(
  input logic clk,
  input logic rst,
  input logic en,
  input logic [3:0] a,
  input logic [3:0] b
);
  // Zero replication widens the design if any property hits a gap.
  wire zero_rep = {{0{1'b0}}, en};
  logic [3:0] q;
  sub u_dut(.clk(clk), .rst(rst), .a(a), .b(b), .q(q));

  // Named property with local capture, [*1:$], [*0:$], and ternary consequent.
  property p_unbounded_capture;
    logic [3:0] saved;
    @(posedge clk)
      (rst ##1 (!rst && !en)[*1:$] ##1 (!rst && en, saved = a) ##1 (!rst)[*0:$] ##1 !rst)
      |-> (saved[0] ? (saved[0] == 1'b1) : (saved[0] == 1'b0));
  endproperty
  a_unbounded_capture: assert property (p_unbounded_capture);

  // Named property with [*] wildcard repetition and failing consequent.
  property p_star_bad;
    @(posedge clk) (rst ##1 (!rst)[*] ##1 en) |-> (a == b);
  endproperty
  a_star_bad: assert property (p_star_bad);

  // Named property covering extended binary operators and ternary expressions.
  property p_expr_ops;
    @(posedge clk) disable iff (rst)
      ((a[0] ? (a + 4'd0) : a) == a) &&
      (((a >> 1) == (a >>> 1)) && ((a << 1) == (a <<< 1))) &&
      (((a === a) && !(a !== a))) &&
      (((a ~^ a) == 4'hF) && ((en -> en) && (en <-> en))) &&
      (((b == 4'd2) -> ((a / 4'd2) == (a >> 1) && (a % 4'd2) == {3'd0, a[0]}))) &&
      ((2'd2 ** 2'd1) == 2'd2);
  endproperty
  a_expr_ops: assert property (p_expr_ops);

  // Named property covering SVA sequence/property operators in declarations.
  property p_sva_ops;
    @(posedge clk)
      (accept_on(1'b0) (en |-> en)) and
      ((en throughout (en ##1 en)) |-> (en || !en)) and
      ((en[*1] intersect en[*1]) |-> en) and
      ((en within (1'b1 ##1 en)) |-> en) and
      weak((en || !en) ##1 (en || !en));
  endproperty
  a_sva_ops: assert property (p_sva_ops);

  property p_goto_op;
    @(posedge clk) (en[->1]) |-> en;
  endproperty
  a_goto_op: assert property (p_goto_op);

  property p_noncon_op;
    @(posedge clk) (en[=1] ##1 1'b1) |-> 1'b1;
  endproperty
  a_noncon_op: assert property (p_noncon_op);

  // Named property with strong sequence.
  property p_strong_bad;
    @(posedge clk) strong(en ##1 en);
  endproperty
  a_strong_bad: assert property (p_strong_bad);
endmodule
