module main(input wire clk, input bit [2:0] d);
  typedef struct packed { bit [2:0] hi; bit [4:0] lo; } word_t;
  word_t q;
  initial q = 8'h23;
  always @(posedge clk) q.hi <= d;
  bit valid = 0;
  bit [2:0] last;
  always_ff @(posedge clk) begin
    valid <= 1;
    last <= d;
  end
  written: assert property (@(posedge clk) !valid || q.hi == last);
  hold: assert property (@(posedge clk) q.lo == 5'd3);
endmodule
