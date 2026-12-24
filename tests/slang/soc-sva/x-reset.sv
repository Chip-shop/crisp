// A register that resets to 'x can hold any value until a store.
module main(input clk, rst_n, en, input [7:0] d);
  logic [7:0] key, mixed, words [2];
  always_ff @(posedge clk, negedge rst_n)
    if(!rst_n) key <= 'x; else if(en) key <= d;
  always_ff @(posedge clk, negedge rst_n)
    if(!rst_n) mixed <= 8'b1010_xxxx; else if(en) mixed <= d;
  always_ff @(posedge clk, negedge rst_n)
    if(!rst_n) for(int i = 0; i < 2; i++) words[i] <= {4'(i), 4'bx};
    else if(en) words[0] <= d;
  default clocking @(posedge clk); endclocking
`ifdef FOUR_STATE
  unknown: assert property (!rst_n |-> $isunknown(key));
  known: assert property (!rst_n |-> mixed[7:4] === 4'hA);
  exact: assert property (!rst_n |-> mixed === 8'b1010_xxxx);
  element: assert property (!rst_n |-> words[1] === 8'b0001_xxxx);
  wrong_zero: assert property (!rst_n |-> key === 0);
  wrong_known: assert property (!$isunknown(key));
`else
  store: assert property (rst_n && en ##1 rst_n |-> key == $past(d));
  hold: assert property (rst_n && !en ##1 rst_n |-> $stable(key));
  known: assert property (!rst_n |-> mixed[7:4] == 4'hA);
  known_after: assert property (!rst_n ##1 rst_n |-> mixed[7:4] == 4'hA);
  element: assert property (
    !rst_n |-> words[1][7:4] == 1 && words[0][7:4] == 0);
  wrong_zero: assert property (!rst_n |-> key == 0);
  wrong_nonzero: assert property (!rst_n |-> key != 0);
  wrong_after: assert property (!rst_n ##1 rst_n |-> key == 0);
  wrong_value: assert property (!rst_n ##1 rst_n |-> key != 8'h5a);
  wrong_bits: assert property (!rst_n |-> mixed[3:0] == 0);
  wrong_known: assert property (!rst_n |-> mixed[7:4] == 4'hB);
  wrong_element: assert property (!rst_n ##1 rst_n |-> words[1][3:0] == 0);
`endif
endmodule
