module main(input wire clk, en, d);
  always @(posedge clk) begin : blk
    if(en) begin : checked
      assume(d);
      p: assert(d);
    end
  end
  outside: assert property (@(posedge clk) d);
endmodule
