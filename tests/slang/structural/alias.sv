module main(input bit clk, d, en, input wire [3:0] data);
  wire a, b, c;
  alias a = b = c;
  assign a = en ? d : 1'bz;
  assign c = en ? 1'bz : ~d;

  wire [3:0] x, y;
  wire [0:3] z;
  alias x = y;
  alias y = z;
  assign z = data;

  scalar: assert property (@(posedge clk) b == (en ? d : ~d) && a == c);
  vector: assert property (@(posedge clk) x == data && y[3] == z[0]);
  wrong: assert property (@(posedge clk) x[0] == b);
endmodule
