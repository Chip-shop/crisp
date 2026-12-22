module main(input wire clk, input bit [7:0] d);
  typedef struct packed { bit [7:0] f; } t_s;
  if (1) begin : g
    t_s q;
    assign q.f = d;
    p: assert property (@(posedge clk) q.f == d);
  end
endmodule
