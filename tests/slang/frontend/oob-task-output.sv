module main(input bit clk, input logic [1:0] a);
  logic [2:0] r;
  task automatic put(output logic [1:0] o, input logic [1:0] i);
    o = i;
  endtask
  always_ff @(posedge clk) put(r[3:2], a);
  p: assert property (@(posedge clk) r[0] == r[0]);
endmodule
