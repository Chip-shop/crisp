interface bus(input bit clk, d);
  default clocking cb @(posedge clk);
`ifdef SKEW
    input #1 d;
`endif
  endclocking
  bit q;
  always_ff @(posedge clk) q <= d;
  modport m(clocking cb, input d, q);
  captured: assert property (d |=> q);
endinterface

module observe(bus.m link, input bit local_clk);
  local_p: assert property (@(posedge local_clk) link.d |=> link.q);
  via_port: assert property (@(link.cb) link.d |=> link.q);
  wrong: assert property (@(link.cb) link.q == link.d);
endmodule

module main(input bit clk, d);
  bus b(clk, d);
  observe u(b, clk);
  default clocking cb @(posedge clk); endclocking
  inherited: assert property (d == b.d);
endmodule
