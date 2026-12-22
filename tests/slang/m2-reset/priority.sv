module main(input bit clk, rst_n, set, d);
  bit q, r, s;
  always_ff @(posedge set or posedge clk or negedge rst_n) begin
    begin
      if (rst_n == 1'b0) q <= 0;
      else begin
`ifdef MISMATCH
        if (!set) q <= 1;
`else
        if (set == 1'b1) q <= 1;
`endif
        else q <= d;
`ifdef EXTRA
        q <= d;
`endif
      end
    end
  end
  always_ff @(posedge clk or negedge rst_n)
    if (~rst_n) r <= 0; else r <= d;
  always_ff @(posedge clk or negedge rst_n or posedge set)
    if (!rst_n || set) s <= 0; else s <= d;

  reset_now: assert property (@(posedge clk) !rst_n |-> !q && !r && !s);
  set_now: assert property (@(posedge clk) rst_n && set |-> q && !s);
  released: assert property (@(posedge clk) 1 |=> !rst_n || set ||
    q == $past(rst_n && (set || d)));
  inverted: assert property (@(posedge clk) 1 |=> !rst_n ||
    r == $past(rst_n && d));
  wrong: assert property (@(posedge clk) set |-> q);
endmodule
