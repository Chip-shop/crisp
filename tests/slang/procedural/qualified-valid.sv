module main(input bit a, b);
  bit u, u0, p, cu, cu0, cp;
  always_comb begin
    unique if (a) u = 1; else if (!a) u = 0;
    u0 = 0;
    unique0 if (a && b) u0 = 1; else if (a && !b) u0 = 0;
    priority if (a) p = 1; else if (!a || b) p = 0;
    unique case (1'b1)
      a, a && b: cu = 1;
      !a: cu = 0;
    endcase
    cu0 = 0;
    unique0 casez ({a,b})
      2'b10: cu0 = 0;
      2'b11: cu0 = 1;
    endcase
    priority case (1'b1)
      a: cp = 1;
      !a || b: cp = 0;
    endcase
  end
endmodule
