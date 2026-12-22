module main(input bit clk, seed);
  localparam bit [2:0] START = 3'd4;
  bit [2:0] count = START + 3'd1;
  bit a = 1;
  bit saved = seed;
  always_ff @(posedge clk) begin
    count <= count + 3'd1;
    a <= 0;
  end
  source: assert property (@(posedge clk)
    (!a || ($past(a) && !$past(!a) && $past(count) == 5)) &&
    $past(count, 2) == 5);
endmodule
