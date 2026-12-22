module main(input bit clk, en, d, input bit [1:0] sel, output logic q);
  always_latch if (en) q = d;

  logic [1:0] r = 2'b10;
  always_latch begin
    case (sel)
      0: r <= {d, en};
      1: r <= {en, d};
    endcase
  end

  transparent: assert property (@(posedge clk) en |-> q == d);
  retained: assert property (@(posedge clk) 1 |=> en || q == $past(q));
  first: assert property (@(posedge clk) sel == 0 |-> r == {d, en});
  second: assert property (@(posedge clk) sel == 1 |-> r == {en, d});
  closed: assert property (@(posedge clk) 1 |=> !sel[1] || r == $past(r));
  initial if (sel[1]) startup: assert (r == 2'b10);
  tracks: assert property (@(posedge clk) en |=> en || q == d);
endmodule
