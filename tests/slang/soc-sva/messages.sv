// Simulation output: message-only processes, files and strings, and final
// blocks. None has an effect in a cycle, and none may hide an update.
module main(input clk, input a, output logic q);
  int f, n;
  initial begin
    string name;
    $sformat(name, "trace_%0d.log", 1);
    f = $fopen(name, "w");
  end
  always @(negedge clk) if(a) $display("%m %b", q);
  always_ff @(posedge clk) begin
    if(a) $fwrite(f, "%b\n", a);
    q <= a;
  end
  final begin
    $fclose(f);
`ifdef CHECK
    assert (n == 0) else $error("n");
`elsif UPDATE
    n = n + 1;
`endif
  end
  past: assert property (@(posedge clk) 1 |=> q == $past(a));
  wrong_file: assert property (@(posedge clk) f == 0);
endmodule
