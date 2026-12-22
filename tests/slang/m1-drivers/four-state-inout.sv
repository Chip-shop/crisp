module child(inout wire [1:0] pins, input wire open, output wire [2:0] seen);
  wire [1:0] local_bus;
  alias local_bus = pins;
  assign local_bus[0] = 1'b1;
  assign seen = {open, local_bus};
endmodule
module main(input bit clk, inout tri [3:0] pad);
  wire [2:0] seen;
  assign pad[1] = 1'b0;
  child u(pad[2:1], , seen);
  sample: assert property (@(posedge clk)
    seen === {1'bz, pad[2:1]} && pad[1] === 1'bx);
  external: cover property (@(posedge clk) pad === 4'b10xx);
  hit: cover property (@(posedge clk) pad === 4'bzzxz);
endmodule
