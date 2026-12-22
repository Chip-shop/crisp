module main(input wire clk);
  localparam integer N = 1;
  bit [2:0] count = 3'd5;
  bit [2:0] cycle = 0;
  always_ff @(posedge clk) begin
    count <= count + 3'd1;
    if (cycle < 3'd4) cycle <= cycle + 3'd1;
  end
  cold: assert property (@(posedge clk) cycle >= 3'd2 || $past(count,N+1) == 3'd5);
  first: assert property (@(posedge clk) cycle != 3'd2 || $past(count,2) == 3'd5);
  wrong: assert property (@(posedge clk) cycle != 3'd2 || $past(count,2) == 3'd6);
endmodule
