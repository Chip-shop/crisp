module selected(.q(q[1]));
  output [1:0] q;
  assign q = 2'b10;
endmodule

module selected_port(input wire clk, output wire q);
  selected u(.q(q));
  p: assert property (@(posedge clk) q);
endmodule

module plain();
endmodule

module mixed(q);
  output q;
  plain u();
  reg q, extra;
endmodule

(* keep *) module marked(output wire q);
  assign q = 1'b0;
endmodule

module attr_definition(output wire q);
  marked u(.q(q));
endmodule

module child(output wire q);
  assign q = 1'b0;
endmodule

// An attribute native acts on keeps the gap on a definition or an instance;
// keep above is one native ignores, so attr_definition is lowered.
`ifdef ACTIVE_DEFINITION
(* allconst *) module marked_active(output wire q);
  assign q = 1'b0;
endmodule
module attr_active_definition(output wire q);
  marked_active u(.q(q));
endmodule
`elsif ACTIVE_INSTANCE
module attr_active_instance(output wire q);
  (* anyseq *) child u(.q(q));
endmodule
`endif

// Native parsing rejects connection attributes before selecting a top.
`ifdef CONNECTED
module attr_connected(output wire q);
  child u((* keep *) .q(q));
endmodule
`elsif OPEN
module attr_open;
  child u((* keep *) .q());
endmodule
`endif
