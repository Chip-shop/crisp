module main(input bit clk, en, input bit [3:0] d);
  typedef union tagged packed { void None; bit [3:0] Value; } item_t;
  item_t item;
  bit [3:0] r;
  always_comb begin
    if (en) item = tagged Value d;
    else item = tagged None;
    if (item matches tagged Value .x) r = x;
    else r = 0;
  end
  tag_ok: assert property (@(posedge clk) r == (en ? d : 4'd0));
  wrong: assert property (@(posedge clk) r == d);
endmodule
