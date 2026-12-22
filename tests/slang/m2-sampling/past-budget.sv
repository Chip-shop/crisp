module main(input bit clk, x);
  limit: assert property (@(posedge clk) !$past(x, 4096));
  over: assert property (@(posedge clk) $past(x, 4097));
  deep: assert property (@(posedge clk) $past(x, 1000000));
endmodule
