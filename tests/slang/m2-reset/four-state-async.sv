module main(input bit clk, en, input logic rst_n, input logic [1:0] d);
  parameter bit Fill = 1'b1;
  logic [1:0] q, bank[2];
  for (genvar i = 0; i < 2; i++) begin
    always_ff @(posedge clk or negedge rst_n)
      if (rst_n === 1'b0) begin
        q[i] <= i ? 1'bz : 1'bx;
        bank[i] <= {2{Fill}};
      end else if (en) begin
        q[i] <= d[i];
        bank[i] <= d;
      end
  end
`ifdef EVENTS
  // No clock edges. A 1 to X/Z reset edge takes the data arm.
  bit seen, reset_seen;
  logic [1:0] capture;
  always @(negedge rst_n) begin
    seen <= $isunknown(rst_n);
    reset_seen <= rst_n === 0;
    capture <= d;
  end
  always_comb begin
    idle: assume (!clk && en);
    reset_value: assert (!reset_seen || (q === 2'bzx && bank[1] === 2'b11));
    check_x: assert (!seen || q === capture);
    reached: cover (seen && capture === 2'b01 && q === 2'b01);
  end
`else
  active: assert property (@(posedge clk)
    rst_n === 0 |-> q === 2'bzx && bank[0] === '1 && bank[1] === '1);
  release_q: assert property (@(posedge clk) rst_n === 0 |=> q === 2'bzx);
  unknown_q: assert property (@(posedge clk)
    ($isunknown(rst_n) && en) |=> rst_n === 0 || q === $past(d));
  hold_q: assert property (@(posedge clk)
    (!en && rst_n === 1) |=> rst_n === 0 || q === $past(q));
`endif
endmodule
