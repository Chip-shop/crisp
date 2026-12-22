module lane(input bit clk, input wire en, input wire [1:0] d, output wire [1:0] q);
  assign q = en ? d : 2'b00;
  connected: assert property (@(posedge clk) !en || q == d);
endmodule

module main(input bit clk, input wire en, input wire [7:0] d);
  wire [7:0] q, r;
  lane u[5:2](.*);
  lane v[0:3](clk, en, d, r);
  all_lanes: assert property (@(posedge clk) q == (en ? d : 8'b0) && q == r);
  order_ok: assert property (@(posedge clk) u[2].d == d[1:0] && v[0].d == d[7:6]);
  wrong: assert property (@(posedge clk) v[3].q == u[5].q);
endmodule
