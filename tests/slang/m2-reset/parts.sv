// One process resets the high part of q asynchronously. A clocked process
// without a reset stores the low part, which keeps its value under reset and
// has no initial value.
module main(input bit clk, input logic rst_n, input logic [5:0] d);
  logic [5:0] q;
`ifdef OUTPUT
  task set(output logic [2:0] o);
    o = d[2:0];
  endtask
  always @(posedge clk) begin
    q[2:0] <= d[2:0];
    set(q[2:0]);
  end
`else
  always @(posedge clk)
    if (rst_n) q[2:0] <= d[2:0];
`endif
  always @(posedge clk or negedge rst_n)
    if (!rst_n) q[5:3] <= 3'b000;
    else q[5:3] <= d[5:3];
`ifdef OVERLAP
  always @(posedge clk) q[3:2] <= d[3:2];
`elsif DYNAMIC
  always @(posedge clk) q[d[0]] <= d[1];
`elsif SECOND
  always @(posedge clk) q[1:0] <= d[1:0];
`elsif BLOCKING
  logic [2:0] r;
  always @(posedge clk) begin
    q[2:0] = d[2:0];
    r <= q[2:0];
  end
`endif
  default clocking @(posedge clk); endclocking
  high_reset: assert property (!rst_n |-> q[5:3] == 3'b000);
`ifdef FOUR_STATE
  low_store: assert property (rst_n === 1 |=> q[2:0] === $past(d[2:0]));
  low_hold: assert property (rst_n === 0 |=> q[2:0] === $past(q[2:0]));
  low_reset: assert property (rst_n === 0 |-> q[2:0] === 3'b000);
`else
  high_store: assert property (rst_n ##1 rst_n |-> q[5:3] == $past(d[5:3]));
  low_store: assert property (rst_n |=> q[2:0] == $past(d[2:0]));
  low_hold: assert property (!rst_n |=> q[2:0] == $past(q[2:0]));
  // The reset leaves the low part free: neither value holds.
  low_reset: assert property (!rst_n |=> q[2:0] == 3'b000);
  low_now: assert property (!rst_n |-> q[2:0] == 3'b000);
  low_ones: assert property (!rst_n |-> q[2:0] != 3'b111);
  initial low_initial: assert (q[2:0] == 3'b000);
`endif
endmodule
