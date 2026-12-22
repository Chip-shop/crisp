module main(input bit clk, input logic [7:0] v, input bit [2:0] lo_bits);
  wire [7:0] bits = {<<{v}};
  wire [7:0] pairs = {<<2{v}};
  wire [5:0] mixed = {<<2{v[2:0],lo_bits}};
  wire [7:0] tail = {<<3{v}};
  wire [9:0] padded = {>>{v}};
  logic [3:0] hi, lo;
  logic [5:0] short_word;
  bit prefix;
  logic [3:0] lanes [4:3];
  wire [7:0] again = {<<3{lanes}};
  always_comb begin
    {>>{prefix,{<<3{lanes}}}} = {v[0],v};
    {<<3{hi,lo}} = tail;
    {>>{short_word}} = v;
  end
  reverse_bits: assert property (@(posedge clk)
    bits === {v[0],v[1],v[2],v[3],v[4],v[5],v[6],v[7]});
  groups: assert property (@(posedge clk) pairs === {v[1:0],v[3:2],v[5:4],v[7:6]});
  split: assert property (@(posedge clk) mixed === {lo_bits[1:0],v[0],lo_bits[2],v[2:1]});
  partial: assert property (@(posedge clk) tail === {v[2:0],v[5:3],v[7:6]});
  sizes: assert property (@(posedge clk) padded === {v,2'b0} && short_word === v[7:2]);
  inverse: assert property (@(posedge clk) {hi,lo} === v);
  nested: assert property (@(posedge clk) prefix == (v[0] === 1'b1) &&
    {lanes[4],lanes[3]} === {v[1:0],v[4:2],v[7:5]} && again === v);
  lost_z: assert property (@(posedge clk) v !== 8'b1z00x011 || pairs === 8'b11x0001x);
endmodule
