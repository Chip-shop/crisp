module main(input bit clk);
  bit phase = 0;
  always @(posedge clk) phase <= !phase;

  // The early match can fail while the later one is still pending.
  property later;
    1 ##[0:1] 1 #-# phase;
  endproperty
  either: assert property (@(posedge clk) later);
  advance: assert property (@(posedge clk) 1 ##[0:1] phase #=# !phase);
  next_prop: assert property (@(posedge clk) phase |-> (1 #-# nexttime !phase));
  pending: assert property (@(posedge clk) 1 ##4 1 #-# 1);
  wrong: assert property (@(posedge clk) 1 ##[0:1] phase #-# !phase);
  wrong_next: assert property (@(posedge clk) 1 ##[0:1] phase #=# phase);
  no_match: assert property (@(posedge clk) phase ##4 1 #-# 1);
endmodule
