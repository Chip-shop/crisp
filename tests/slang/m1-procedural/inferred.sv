module main(input bit clk, en, input bit [2:0] d);
  bit q = 1;
  bit [2:0] held = 3'd5, comb;
  always @* if (en) q = d[0];
  always @(en or d) begin
    comb = ~d;
    case (en)
      1: held = d;
    endcase
  end
  transparent: assert property (@(posedge clk)
    !en || (q == d[0] && held == d));
  retain: assert property (@(posedge clk)
    1 |=> en || (q == $past(q) && held == $past(held)));
  complete: assert property (@(posedge clk) comb == ~d);
  initial if (!en) startup: assert (q && held == 3'd5);
  wrong: assert property (@(posedge clk) held == d);
endmodule
