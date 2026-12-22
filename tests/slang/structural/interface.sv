interface bus #(parameter int W = 4)(input bit clk);
  bit [W-1:0] data, saved;
  wire [W-1:0] encoded;
  function automatic bit [W-1:0] encode(input bit [W-1:0] x);
    return ~x;
  endfunction
  assign encoded = encode(data);
  always_ff @(posedge clk) saved <= data;
  internal_check: assert property (@(posedge clk) encoded == ~data);
  modport source(output data);
  modport sink(input clk, saved, encoded, import encode);
endinterface

module drive(input bit [2:0] x, bus.source link);
  assign link.data = x;
endmodule

module stage(link, y);
  bus.sink link;
  output bit [2:0] y;
  always_ff @(posedge link.clk) y <= link.encode(link.saved);
  captures: assert property (@(posedge link.clk) 1 |=> y == ~$past(link.saved));
endmodule

module observe(interface link, output wire [2:0] z);
  assign z = link.encoded;
endmodule

module main(input bit clk, input bit [2:0] x);
  bus #(.W(3)) b(clk);
  drive d(x, b);
  bit [2:0] y, z;
  stage s(.link(b), .y(y));
  observe o(b.sink, z);
  direct: assert property (@(posedge clk) z == ~x);
  pipe: assert property (@(posedge clk) 1 |=> 1 ##1 y == ~$past(x,2));
  wrong: assert property (@(posedge clk) z == x);
endmodule
