module child(input bit [3:0] words [4:5], output wire [3:0] first);
  assign first = words[4];
endmodule
module main(input wire clk, input bit [3:0] a, b);
  bit [3:0] words [3:2];
  wire [3:0] first;
  always_comb begin
    words[3] = a;
    words[2] = b;
  end
  child u(words, first);
  p: assert property (@(posedge clk) first == a);
endmodule
