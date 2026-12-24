// A configuration record with a field that nothing sets, as CVA6Cfg. The known
// fields stay constants. The X bits read as free values.
package p;
  typedef struct packed { int unsigned W; logic [3:0] unset; logic [7:0] k; } cfg_t;
  function automatic cfg_t build();
    cfg_t c;
    c.W = 5;
    c.k = 8'hA5;
    return c;
  endfunction
endpackage
module child #(parameter p::cfg_t C = '0)(input clk, input [7:0] d);
  logic [C.W-1:0] v;
  logic [3:0] u;
  assign v = d[C.W-1:0], u = C.unset;
  function automatic logic any(p::cfg_t c, logic [7:0] x);
    any = 0;
    for(int unsigned i = 0; i < c.W; i++) any |= x[i];
  endfunction
  function automatic logic [C.W-1:0] low(input logic [C.W-1:0] x);
    logic [C.W-1:0] y;
    y = x;
    return y;
  endfunction
  field: assert property (@(posedge clk) C.k == 8'ha5 && C.W == 5 && C.k[0]);
  loop: assert property (@(posedge clk) any(C, d) == |v);
  typed: assert property (@(posedge clk) low(d[C.W-1:0]) == v);
  whole: assert property (@(posedge clk) C != 0);
  wrong_zero: assert property (@(posedge clk) C.unset == 0);
  wrong_value: assert property (@(posedge clk) C.unset != 3);
  wrong_net: assert property (@(posedge clk) u != 7);
endmodule
module main(input clk, input [7:0] d); child #(.C(p::build())) c(.*); endmodule
