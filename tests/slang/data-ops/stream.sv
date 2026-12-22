module main(input bit clk, input bit [7:0] v);
  wire [7:0] forward = {>>{v[7:5], v[4:0]}};
  wire [7:0] backward = {<<{v}};
  wire [7:0] pairs = {<<2{v[7:5], v[4:0]}};
  wire [7:0] partial = {<<3{v}};
  wire [9:0] padded = {>>4{v}};
  bit [3:0] hi, lo, a, b, x, y;
  bit [3:0] lanes [4:3];
  bit prefix;
  wire [7:0] repacked = {<<3{lanes}};
  bit [5:0] shorter;
  bit [7:0] rev;
  struct packed { bit [2:0] x; bit [4:0] y; } p;
  wire [7:0] roundtrip = {<<4{p}};
  always_comb begin
    {<<3{hi,lo}} = partial;
    {>>{a,b}} = v;
    {<<4{x,y}} = v;
    {>>{prefix,{<<3{lanes}}}} = {v[0],v};
    {>>{shorter}} = v;
    {<<{rev}} = v;
    {<<4{p}} = v;
  end
  same: assert property (@(posedge clk) forward == v && padded == {v,2'b0});
  bits: assert property (@(posedge clk) backward == {v[0],v[1],v[2],v[3],v[4],v[5],v[6],v[7]});
  blocks: assert property (@(posedge clk) pairs == {v[1:0],v[3:2],v[5:4],v[7:6]});
  tail: assert property (@(posedge clk) partial == {v[2:0],v[5:3],v[7:6]});
  unpack: assert property (@(posedge clk) {hi,lo} == v && shorter == v[7:2] && rev == backward);
  record: assert property (@(posedge clk) roundtrip == v && p.x == v[3:1]);
  split: assert property (@(posedge clk) {a,b} == v && {y,x} == v);
  nested: assert property (@(posedge clk) prefix == v[0] &&
    {lanes[4],lanes[3]} == {v[1:0],v[4:2],v[7:5]} && repacked == v);
  bad_order: assert property (@(posedge clk) pairs == v);
  bad_unpack: assert property (@(posedge clk) hi == v[3:0]);
endmodule
