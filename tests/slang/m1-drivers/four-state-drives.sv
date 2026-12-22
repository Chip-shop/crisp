module main(input bit clk, input logic d, en);
  wire [5:0] slices;
  assign slices[5] = slices[3];
  assign slices[3:1] = 3'b010;
  assign slices[2:0] = 3'b001;
  tri0 lo;
  tri1 hi;
  wire pos, neg;
  bufif1 (lo, d, en);
  bufif0 (hi, d, en);
  notif1 (pos, d, en);
  notif0 (neg, d, en);

  // Released, driven into conflict, then released again.
  bit [1:0] tick;
  tri bus;
  assign bus = tick == 1 ? 1'b0 : 1'bz;
  assign bus = tick == 1 ? 1'b1 : 1'bz;
  logic saved;
  always @(posedge clk) begin
    tick <= tick + 1;
    saved <= bus;
  end
  always_comb begin
    overlap: assert (slices === 6'b0z0x01);
    enabled: assert (en !== 1'b1 || {lo,hi,pos,neg} === {d & 1'b1,1'b1,~d,1'bz});
    disabled: assert (en !== 1'b0 || {lo,hi,pos,neg} === {1'b0,d & 1'b1,1'bz,~d});
    ambiguous: assert (!$isunknown(en) || {lo,hi,pos,neg} === 4'bxxxx);
    release_bus: assert (bus === (tick == 1 ? 1'bx : 1'bz));
    retain: assert (tick != 2 || (saved === 1'bx && bus === 1'bz));
    mutant: assert (tick != 2 || saved === bus);
  end
endmodule
