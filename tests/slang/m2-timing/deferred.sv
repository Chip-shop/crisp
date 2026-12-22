module main(input bit clk, permit);
  bit q = 0, done = 0;
  initial assume (!clk);
  initial once: cover final (clk);
  startup: cover #0 (!clk && !q);
  always @(posedge clk) begin
    automatic bit captured;
    captured = !q;
    q <= 1;
    blocking: assert final (captured || q);
    old: assert final (q);
    observed: assert #0 (q);
    enabled: cover #0 (!q);
    permitted: assume final (permit);
    check: assert #0 (permit);
  end
  wire gate = clk && q;
  always @(posedge gate) begin
    done <= 1;
    middle: assert final (q && !done);
  end

  // L has clk && !q. M has q && !done. Both glitches settle in O.
  settled: assert final (!clk || q);
  settled0: assert #0 (!q || done);
  env: assume #0 (!clk || q);
  reached: cover final (done);
  always_comb begin
    at_execution: cover (q && !done);
    if (q && !done) begin
      skipped: assert final (0);
      flushed: cover #0 (1);
    end
  end

  // A different process waking on q or done cannot flush this report.
  always_comb if (clk) independent: assert #0 (0);
endmodule
