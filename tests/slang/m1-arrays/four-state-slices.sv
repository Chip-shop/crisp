module main(input bit clk, input logic signed [4:0] i);
  logic [0:2] mem[-2:1], pair[0:1];
  logic [3:1][2:0] packed_words;
  bit [1:3][2:0] binary_words;

  always @(posedge clk) begin
    mem[-2] = 3'bz10;
    mem[-1] = 3'b0z0;
    mem[0] = 3'b01z;
    mem[1] = 3'b101;
    pair = mem[i +: 2];
    mem[i -: 2] = pair;
    if (i === 1)
      partial: assert (pair[0] === 3'b101 && pair[1] === 'x &&
                       mem[0] === 3'b101 && mem[1] === 'x);
    if (i === -2)
      negative: assert (mem[-2] === 3'b0z0 && mem[-1] === 3'b0z0);
    mem[i][0] = 1;
    if (i === -1)
      nested: assert (mem[-1] === 3'b11z && mem[0] === 3'b01z);
    if ($isunknown(i))
      hold: assert (mem[-2] === 3'bz10 && mem[1] === 3'b101 && pair[0] === 'x);

    packed_words = 9'bzz1_00z_xx1;
    binary_words = '1;
    if (i === 3)
      lanes: assert (packed_words[i +: 2] === 6'bxxx_zz1 &&
                     binary_words[i +: 2] == 6'b111_000);
    packed_words[i] = 0;
    if (i === 3) written: assert (packed_words === 9'b000_00z_xx1);
    if ($isunknown(i) || i === 4)
      ignored: assert (packed_words === 9'bzz1_00z_xx1 && binary_words[i] == 0);
  end
endmodule
