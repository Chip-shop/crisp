module bus(inout tri [0:1] pad, inout wire line, input bit d, output wire seen);
  assign pad[0] = d;
  assign line = pad[1];
  assign seen = pad[1];
endmodule
module main(input bit clk, a, b);
  wire [7:4] pad;
  wire [0:2] line;
  wire seen;
  assign pad[5] = a;
  bus u(pad[6:5], line[2], b, seen);
  read: assert property (@(posedge clk) seen == a && line[2] == a);
  drive: assert property (@(posedge clk) pad[6] == b);
  wrong: assert property (@(posedge clk) pad[5] == b);
endmodule
