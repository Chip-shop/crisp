module gate(input wire [3:0] a, b, output wire [3:0] y, output wire eq);
  assign y = a & b;
  assign eq = a == b;
endmodule

module main(input bit clk, input wire [3:0] a, b);
  wire [3:0] y, mixed, short_name;
  wire eq;
  gate wild(.*);
  gate override_ports(.b(~b), .y(mixed), .*, .eq());
  gate shorthand(.a, .b, .y(short_name), .eq());
  all_ports: assert property (@(posedge clk) y == (a & b) && eq == (a == b));
  override_b: assert property (@(posedge clk) mixed == (a & ~b));
  named: assert property (@(posedge clk) short_name == y);
  wrong: assert property (@(posedge clk) y == mixed);
endmodule
