module child(inout wire y, input wire en,d, output wire seen);
  assign y = en ? d : 1'bz;
  assign seen = y;
endmodule
module main(input wire clk, input wire ea,eb,a,b);
  wire line, seen;
  assign line = ea ? a : 1'bz;
  child u(line, eb, b, seen);
  shared: assert property (@(posedge clk) line == seen);
  parent: assert property (@(posedge clk) !ea || eb || line == a);
  other: assert property (@(posedge clk) ea || !eb || line == b);
endmodule
