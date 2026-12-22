package cfg;
  typedef struct packed { logic [3:0] hi, lo; } pair_t;
  parameter pair_t VALUE = 8'h81;
endpackage
module child #(parameter string FILE = "")(output logic [7:0] y);
  initial begin
    assert (cfg::VALUE.hi == 8) else $error("bad parameter");
    if (FILE != "") $finish;
  end
  assign y = cfg::VALUE;
endmodule
module main #(parameter string FILE = "")(input bit clk);
  logic [0:1][3:0] lanes;
  child #(.FILE(FILE)) u(lanes);
  bit [7:0] sum;
  always_comb begin
    sum = 0;
    for (int i=0; i<2; i++) begin
      automatic logic [3:0] tmp;
      tmp = lanes[i];
      sum = sum + tmp;
    end
  end
  order: assert property (@(posedge clk) lanes[0] == 8 && lanes[1] == 1 && sum == 9);
  bad: assert property (@(posedge clk) lanes[0] == 1);
endmodule
