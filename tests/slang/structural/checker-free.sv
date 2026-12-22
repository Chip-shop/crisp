module main(input bit clk, d);
  checker choose(input bit clk, d);
    rand bit choice;
    match: assume property (@(posedge clk) choice == d);
    same: assert property (@(posedge clk) choice == d);
    seen: cover property (@(posedge clk) choice);
    changes: assert property (@(posedge clk) choice |=> choice);
  endchecker
  choose c(clk, d);
endmodule
