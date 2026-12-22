module sub(input bit clk, en, input wire [1:0] a, output wire [1:0] y);
  assign y = en ? ~a : 2'b00;
  lane: assert property (@(posedge clk) !en || y == ~a);
endmodule

module main(input bit clk, en, input bit [7:0] a);
  wire [7:0] y;
  sub u[1:0][2:3](clk, en, a, y);
  result: assert property (@(posedge clk) y == (en ? ~a : 8'b0));
  order_ok: assert property (@(posedge clk)
    u[1][2].a == a[7:6] && u[0][3].a == a[1:0]);
  wrong: assert property (@(posedge clk) u[1][3].y == u[0][2].y);
endmodule
