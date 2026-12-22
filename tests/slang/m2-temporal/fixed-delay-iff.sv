module main(input bit clk, input bit rst, input bit en);
  bit toggle = 0;
  always_ff @(posedge clk)
    toggle <= rst ? 1'b0 : ~toggle;

  property p_toggle_good;
    @(posedge clk) (##1 (en && !rst) |-> (toggle iff s_nexttime !toggle));
  endproperty
  good: assert property(p_toggle_good);

  property p_toggle_bad;
    @(posedge clk) (##1 (en && !rst) |-> (toggle iff s_nexttime toggle));
  endproperty
  bad: assert property(p_toggle_bad);

  property p_chain_good;
    @(posedge clk) ((!rst ##1 !rst) |-> (toggle iff s_nexttime !toggle));
  endproperty
  chain_good: assert property(p_chain_good);
endmodule
