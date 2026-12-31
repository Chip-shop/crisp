module source(input logic clk, rst_n, input logic [2:0] d, output wire [2:0] w);
  if (1) begin : bank
    logic [2:0] q;
    always_ff @(posedge clk or negedge rst_n)
      if (!rst_n) q[0] <= 0; else q[0] <= d[0];
    always_ff @(posedge clk or negedge rst_n)
      if (!rst_n) q[2:1] <= 0; else q[2:1] <= d[2:1];
    assign w[0] = q[0];
    assign w[2:1] = q[2:1];
  end
endmodule

module relay(input logic [2:0] in, output logic flush);
  const bit off = 0;
  wire low = in[0] || off;
  always_comb begin
    flush = low || (|in[2:1]);
  end
endmodule

module link(input logic clk, rst_n, input logic [2:0] d, output wire flush);
  wire [2:0] w;
  source u(clk, rst_n, d, w);
  relay r(w, flush);
endmodule

module main(input logic clk, rst_n, input logic [2:0] data);
  logic [2:0] d;
  always_ff @(posedge clk) d <= data;
  wire clear, other;
  link a(clk, rst_n, d, clear);
  link b(clk, rst_n, ~d, other);
  // An unconnected lane outside the selected range is irrelevant.
  wire [2:0] selected;
  assign selected[2:1] = a.r.in[2:1];
  slice: assert property (@(posedge clk) disable iff (!rst_n || selected[2:1]) !d[2:1]);
  // Each disable sees this edge's d through its own instance.
  direct: assert property (@(posedge clk) disable iff (!rst_n || clear) !d);
  nested: assert property (@(posedge clk) disable iff (!rst_n || b.r.in) &d);
  wrong: assert property (@(posedge clk) disable iff (!rst_n || other) !d);
endmodule
