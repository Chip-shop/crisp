module child(input logic clk, d, output logic q);
`ifdef LOOP
  assign q = !d;
`elsif BLOCKING
  always @(posedge clk) q = d;
`elsif ASYNC
  always_ff @(posedge clk or negedge d)
    if (!d) q <= 0; else q <= 1;
`else
  always_ff @(posedge clk) q <= d;
`endif
endmodule

module main(input logic clk, en);
  wire q;
`ifdef LOOP
  child u(clk, q, q);
`else
  logic d;
  always_ff @(posedge clk) d <= en;
  child u(clk, d, q);
`endif
`ifdef OVERLAP
  wire [2:0] w;
  assign w[1:0] = {q, en};
  assign w[2:1] = {en, q};
  bad: assert property (@(posedge clk) disable iff (w[1]) en);
`elsif MIXED
  bad: assert property (@(posedge clk) disable iff (en && u.q) 1 |=> en);
  // A conditional X can leave a masked constraint after flattening.
  wire data, flush;
  assign data = en ? u.q : 1'bx;
  assign flush = data || u.q;
  masked: assert property (@(posedge clk) disable iff (flush) en);
`else
  bad: assert property (@(posedge clk) disable iff (u.q) en);
`endif
endmodule
