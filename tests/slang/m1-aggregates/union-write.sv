module main(input wire clk, input bit [3:0] d);
  typedef union packed { bit [7:0] word; struct packed { bit [3:0] hi; bit [3:0] lo; } h; } word_t;
  word_t u;
  initial u = 8'h05;
  always @(posedge clk) u.h.hi <= d;
  bit valid = 0;
  bit [3:0] last;
  always @(posedge clk) begin
    valid <= 1;
    last <= d;
  end
  written: assert property (@(posedge clk) !valid || u.word[7:4] == last);
  hold: assert property (@(posedge clk) u.word[3:0] == 4'h5);
endmodule
