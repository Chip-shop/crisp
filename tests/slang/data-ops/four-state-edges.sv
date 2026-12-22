module main(input logic clk, input bit tick, idle);
  logic first, second;
  bit up, down, seen;
  initial first = clk;
  always @(posedge tick) begin
    second <= clk;
    seen <= 1;
  end
  logic q;
  always_comb stopped: assume (!idle);
  // Use the same 16 pairs as an asynchronous reset with the clock
  // held low. 0 -> X/Z wakes the process and takes the else branch.
  always_ff @(posedge idle or posedge clk)
    if (clk) q <= 1'b0;
    else q <= 1'b1;
  always @(posedge clk) up <= 1;
  always @(negedge clk) down <= 1;

  // At bound 2, seen implies a tick at slot 1, so first and second
  // are the two arbitrary clock levels bracketing that slot.
  always_comb if (seen) begin
    case ({first, second})
      2'b01, 2'b0x, 2'b0z, 2'bx1, 2'bz1: rise: assert (up && !down);
      2'b10, 2'b1x, 2'b1z, 2'bx0, 2'bz0: fall: assert (down && !up);
      default: quiet: assert (!up && !down);
    endcase
    if (first === 1'b0 && $isunknown(second))
      reset_x: assert (q === 1'b1);
    if (second === 1'b1) reset_one: assert (q === 1'b0);
    if (first === 1'bx && second === 1'bz) untouched: assert (q === 1'bx);
    hit: cover (first === 1'b0 && second === 1'bx && up);
  end
endmodule
