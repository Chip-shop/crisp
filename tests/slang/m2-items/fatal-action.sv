module main;
  int count;
  initial begin
    good: assert (1) else $fatal(1, "unexpected");
    bad: assert (0) else $fatal(1, "failed");
    halted: assert (0) else begin $error("failed"); $stop; end
`ifdef EFFECT
    assert (0) else $fatal(1, "%d", count++);
`endif
  end
endmodule
