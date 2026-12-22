module main(input bit clk, a, b);
  bit [1:0] u, u0, p, cu, cu0, cp;
  always_comb begin
    u = 0;
    unique if (a) u = 1; else if (b) u = 2;
    u0 = 0;
    unique0 if (a) u0 = 1; else if (b) u0 = 2;
    p = 0;
    priority if (a) p = 1; else if (b) p = 2;

    unique casez ({a,b})
      2'b1?: cu = 1;
      2'b?1: cu = 2;
      default: cu = 0;
    endcase
    cu0 = 0;
    unique0 case (1'b1)
      a: cu0 = 1;
      b: cu0 = 2;
    endcase
    cp = 0;
    priority case (1'b1)
      a: cp = 1;
      b: cp = 2;
    endcase
  end
  wire [1:0] expected = a ? 1 : b ? 2 : 0;
  branches: assert property (@(posedge clk)
    u == expected && u0 == expected && p == expected);
  items: assert property (@(posedge clk)
    cu == expected && cu0 == expected && cp == expected);
  overlap: assert property (@(posedge clk) !(a && b));
  missing: assert property (@(posedge clk) a || b);
`ifdef CHECK_INITIAL
  initial priority if (0) begin end else if (0) begin end
`endif
endmodule
