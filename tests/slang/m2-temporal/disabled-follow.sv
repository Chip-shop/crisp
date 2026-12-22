module main(input bit clk, rst);
  // Alternate live attempts and reset cycles.
  phase: assume property (@(posedge clk) 1 |=> rst != $past(rst));
  same: assert property (@(posedge clk) disable iff (rst) !rst #-# !rst);
  advance: assert property (@(posedge clk) disable iff (rst) 1 #=# !rst);
  early: assert property (@(posedge clk) disable iff (rst) rst #=# 1);
  instant: assert property (@(posedge clk) disable iff (rst) 1 #-# (rst && !rst));
  property window;
    disable iff (rst) 1 ##[0:2] 1 #-# (rst && !rst);
  endproperty
  later: assert property (@(posedge clk) window);
  mid: assert property (@(posedge clk) disable iff (rst) 1 ##2 1 #=# !rst);
  lost: assert property (@(posedge clk) disable iff (rst) rst ##2 1 #-# 1);
endmodule
