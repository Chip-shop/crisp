module main(input wire clk, input bit addr);
  bit [3:0] words [0:1];
  initial begin
    words[0] = 4'd3;
    words[1] = 4'd6;
  end
  always @(posedge clk) begin
    words[0] <= words[1];
    words[1] <= words[0];
  end
  p: assert property (@(posedge clk) !addr || words[addr] != 4'd3);
endmodule
