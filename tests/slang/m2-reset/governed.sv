// Declarations before the reset test and a loop over the reset image do not
// add an update on the reset edge.
module main(input clk, input rst, input d);
  reg [3:0] q = 0, s = 0;
  integer k;
  always @(posedge clk or posedge rst) begin : shift
    integer i;
    if(rst) begin
      for(i = 0; i < 4; i = i + 1) q[i] <= 1'b0;
    end else
      q <= {q[2:0], d};
  end
  always @(posedge clk or posedge rst)
    if(rst) for(k = 0; k < 4; k = k + 1) s[k] <= 0;
    else s <= {s[2:0], d};
  always_comb same: assert(s == q);
endmodule
