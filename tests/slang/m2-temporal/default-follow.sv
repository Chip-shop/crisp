module main(input bit clk, rst);
  default disable iff (rst);
  phase: assume property (@(posedge clk) disable iff (0) 1 |=> rst != $past(rst));
  cancel: assert property (@(posedge clk) 1 ##[0:2] 1 #-# (rst && !rst));
  next_cancel: assert property (@(posedge clk) 1 ##[0:2] 1 #=# (rst && !rst));
  early: assert property (@(posedge clk) rst ##[1:2] 1 #-# 1);
  override: assert property (@(posedge clk) disable iff (0) 1 ##[0:2] 1 #=# (rst && !rst));
  property window;
    1 ##[0:2] 1 #-# (rst && !rst);
  endproperty
  named: assert property (@(posedge clk) window);
endmodule
