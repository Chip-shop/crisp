module main(input bit clk, input logic signed [3:0] n, input logic [3:0] d);
  logic signed [7:0] ext;
  unknown: assert property (@(posedge clk) $isunknown(d) == ((^d) === 1'bx));
  initial begin
    ext = n;
    indexed: assert ({n[3 -: 2], n[0 +: 2]} === n);
    sign: assert (ext === {{4{n[3]}},n});
    shift: assert ((n >>> 1) === $signed({n[3], n[3:1]}));
    logical: assert ((n >> 2) === {2'b00,n[3:2]});
    lshift: assert ((n << 1) === {n[2:0],1'b0});
    ashift: assert ((n <<< 1) === {n[2:0],1'b0});
    distance: assert ((n << 4'bx000) === 4'bxxxx);
    if (d >= 4) huge: assert ((n >>> d) === $signed({4{n[3]}}));
    if ($isunknown(d)) begin
      badshift: assert ((n >> d) === 4'bxxxx);
      sum: assert ((n + d) === 4'bxxxx);
      difference: assert ((d - d) === 4'bxxxx);
      product: assert ((d * 4'd0) === 4'bxxxx);
      neg: assert ((-d) === 4'bxxxx);
      pos: assert ((+d) === 4'bxxxx);
      lt: assert ((n < d) === 1'bx);
    end
    truth: assert ({!2'b1x, 2'b1x && 2'b1z, 2'b1x -> 1'b0, 2'b1x <-> 1'b1} === 4'b0101);
    reductions: assert ({&2'b0x, ~&2'b0z, |2'b1z, ~|2'b1x, ^2'b1x, ~^2'bz0} === 6'b0110xx);
    known: assert ({^4'b0111, ~^4'b0000} === 2'b11);
    arithmetic: assert ({4'd15 + 4'd2, 4'd0 - 4'd1, 4'd7 * 4'd3} === 12'h1f5);
    mismatch: assert ({2'b0x == 2'b10, 2'b0z != 2'b11, 2'bx0 ==? 2'b11} === 3'b010);
    binary_lhs: assert (~(1'b1 ==? 1'bz) === 1'b0);
    merge: assert ((1'bx ? 4'b1010 : 4'b1001) === 4'b10xx);
    mux_known: assert ((2'b1x ? 2'bxz : 2'b10) === 2'bxz);
    sys: assert ($isunknown(4'b01xz) && $countones(5'b1xz10) == 2);
    if (n === 4'b1101) begin
      cmp: assert (n < 4'sd1 && n <= -4'sd3 && n > -4'sd4);
      mask: assert ($countones(n) == 3 && !$isunknown(n));
    end
  end
endmodule
