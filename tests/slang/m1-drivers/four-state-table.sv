// Each lane is independent. The free words cover all 16 pairs and 64
// triples per lane, including every permutation and mixed-lane pattern.
module main(input logic [1:0] a, b, c);
  function automatic logic [2:0] pair(input logic x, y);
    // Columns are wire, wired AND and wired OR.
    case ({x,y})
      2'b00, 2'b0z, 2'bz0: pair = 3'b000;
      2'b11, 2'b1z, 2'bz1: pair = 3'b111;
      2'b01, 2'b10: pair = 3'bx01;
      2'b0x, 2'bx0: pair = 3'bx0x;
      2'b1x, 2'bx1: pair = 3'bxx1;
      2'bzz: pair = 3'bzzz;
      default: pair = 3'bxxx;
    endcase
  endfunction
  wire [1:0] w = a;
  wand [1:0] wa = b;
  wor [1:0] wo = a;
  assign w = b;
  assign wa = a;
  assign wo = b;

  tri [1:0] t;
  triand [1:0] ta;
  trior [1:0] tor;
  assign t = a, t = b, t = c;
  assign ta = b, ta = c, ta = a;
  assign tor = c, tor = a, tor = b;
  wire [1:0] reverse_order = c;
  assign reverse_order = b, reverse_order = a;

  always_comb begin
    pairs: assert ({w[0],wa[0],wo[0],w[1],wa[1],wo[1]} ===
                   {pair(a[0],b[0]),pair(a[1],b[1])});
    triples: assert ({t,ta,tor} ===
      {pair(w[1],c[1])[2], pair(w[0],c[0])[2],
       pair(wa[1],c[1])[1], pair(wa[0],c[0])[1],
       pair(wo[1],c[1])[0], pair(wo[0],c[0])[0]});
    order: assert (t === reverse_order);
  end
endmodule
