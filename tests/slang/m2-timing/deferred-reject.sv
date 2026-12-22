module main(input bit clk, a);
  bit q;
  task write_q;
    q = 1;
  endtask
  always @(posedge clk) begin : checks
`ifdef DISABLE
    assert #0 (a);
    if (a) disable checks;
`elsif TIMING
    #0 assert final (a);
`else
    assert #0 (a) else write_q();
`endif
  end
endmodule
