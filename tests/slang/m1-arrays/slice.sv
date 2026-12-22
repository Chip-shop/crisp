module main(input wire clk, input bit [7:0] data);
  bit [3:0][3:0] words;
  bit [7:0] old;
  bit valid = 0;
  always @(posedge clk) begin
    words[2:1] <= data;
    old <= data;
    valid <= 1;
  end
  first: assert property (@(posedge clk) !valid || words[2] == old[7:4]);
  second: assert property (@(posedge clk) !valid || words[1] == old[3:0]);
endmodule
