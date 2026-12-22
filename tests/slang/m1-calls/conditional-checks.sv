module main(input bit clk, input logic sel);
  function automatic logic [2:0] pick(input logic enabled);
    priority if (enabled) return 3'bz01;
    return 3'bz11;
  endfunction
  wire [2:0] out = sel ? pick(1'b1) : pick(1'b0);
  wire [2:0] safe = (sel === 1'b1) ? pick(sel) : 3'bz11;
  wire [2:0] both = 1'bx ? pick(1'b0) : pick(1'b1);
  wire skipped = 1'b0 && pick(1'b0);
  wire taken = 1'bx || pick(1'b0);
  logic_results: assert property (@(posedge clk) !skipped && taken);
  merge: assert property (@(posedge clk) !$isunknown(sel) || out === 3'bxx1);
  guarded: assert property (@(posedge clk) safe === (sel === 1'b1 ? 3'bz01 : 3'bz11));
  ambiguous: assert property (@(posedge clk) both === 3'bxx1);
`ifdef EFFECT
  int count;
  function automatic int update();
    count = count + 1;
    return count;
  endfunction
  wire [31:0] bad = sel ? update() : 0;
`endif
endmodule
