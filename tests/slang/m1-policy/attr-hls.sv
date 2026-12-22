// HLS-style spellings native ignores: fsm_encoding and ram_style on
// declarations, dissolve_hierarchy on an instance, parallel_case on a case
// statement. The child's output is observed by a property.
module child(input bit clk, input bit [1:0] s, output bit [1:0] q);
  (* fsm_encoding = "none" *) bit [1:0] state = 2'd0;
  always @(posedge clk)
    (* parallel_case *) case(state)
      2'd0: state <= s;
      default: state <= 2'd0;
    endcase
  assign q = state;
endmodule
module main(input bit clk, input bit [1:0] s);
  (* ram_style = "block" *) bit [1:0] mem [0:1];
  bit [1:0] q;
  (* dissolve_hierarchy *) child c(.clk(clk), .s(s), .q(q));
  initial begin mem[0] = 2'd1; mem[1] = 2'd2; end
  rom: assert property (@(posedge clk) mem[0] == 2'd1 && mem[1] == 2'd2);
  idle: assert property (@(posedge clk) q == 2'd0);
endmodule
