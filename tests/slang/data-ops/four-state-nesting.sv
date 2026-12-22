// The encoding of a four-state operator refers to its operands several times.
// Nested to this depth, it must share them rather than write them out.
module chain(input logic [3:0] a, b, c, output logic [3:0] y, z, w);
  function automatic logic [3:0] f(input logic [3:0] p, q);
    if(q) return {3'b0, q || p};
    return p + q;
  endfunction
  always_comb begin
    y = a;
    for(int i = 0; i < 6; i++) begin
      y = {3'b0, y || b};
      y = y ? c : y + a;
      y = {3'b0, (y != b) >= (&y)};
      y = f(y, c);
      if(y) y = y ^ c; else y[1] = b[0];
    end
  end
  assign z = !(!(!(!(!(!(!(!(!(!(!(!(a || b) || b) || c) || b) || c) || b)
    || c) || b) || c) || b) || c) || b);
  assign w = a[0] ? b : a[1] ? c : a[2] ? b : a[3] ? c : b[0] ? a : b[1] ? c
    : b[2] ? a : b[3] ? c : c[0] ? a : c[1] ? b : c[2] ? a : c[3] ? b : a;
endmodule
// Each bit of a net reads the one before it.
module ripple(input logic [3:0] a, b, output wire [24:0] t);
  assign t[0] = a[0];
  for(genvar i = 0; i < 24; i++)
    assign t[i+1] = (t[i] & a[i%4]) | (t[i] ^ b[i%4]);
endmodule
module main(input clk);
  wire [3:0] y0, z0, w0, y1, z1, w1, y2, z2, w2;
  chain u0(4'b0000, 4'b0110, 4'b1001, y0, z0, w0);
  chain u1(4'b00x0, 4'b00x0, 4'b0x00, y1, z1, w1);
  chain u2(4'bx000, 4'b0000, 4'b0001, y2, z2, w2);
  wire [24:0] t0, t1;
  ripple r0(4'b0101, 4'b0110, t0);
  ripple r1(4'b00x1, 4'b0010, t1);
  p_y0: assert property (@(posedge clk) y0 === 4'b1000);
  p_z0: assert property (@(posedge clk) z0 === 4'b0000);
  p_w0: assert property (@(posedge clk) w0 === 4'b1001);
  p_y1: assert property (@(posedge clk) y1 === 4'bxx0x);
  p_z1: assert property (@(posedge clk) z1 === 4'b000x);
  p_w1: assert property (@(posedge clk) w1 === 4'b0xx0);
  p_y2: assert property (@(posedge clk) y2 === 4'b0000);
  p_z2: assert property (@(posedge clk) z2 === 4'b0001);
  p_w2: assert property (@(posedge clk) w2 === 4'bx00x);
  p_t0: assert property (@(posedge clk) t0 === 25'b1101110111011101110111011);
  p_t1: assert property (@(posedge clk) t1 === 25'bxxxxxxxxxxxxxxxxxxxxxxx11);
  wrong: assert property (@(posedge clk) y1 === 4'bxx00);
endmodule
