module main(input bit clk, input logic [4:1] v);
  wire [3:0] x = {1'bx, v[2:1], 1'bz};
  single: assert property (@(posedge clk) $onehot(x) ==
    ((v[1] === 1'b1) ^ (v[2] === 1'b1)));
  optional: assert property (@(posedge clk) $onehot0(x) == (v[2:1] !== 2'b11));
  bounds: assert property (@(posedge clk) $bits(v) == 4 && $low(v) == 1);
  wrong: assert property (@(posedge clk) $onehot(x) == $onehot0(x));
endmodule
