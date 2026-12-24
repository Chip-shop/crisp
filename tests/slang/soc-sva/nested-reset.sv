// Processes in nested generate loops that each reset one part of an array.
module child(
  input clk, rst_n, input [1:0] en, input [3:0][7:0] d,
  output logic [2:1][1:0] err, output logic [15:0] data [0:1],
  output logic [0:3][3:0] asc, output logic [7:0] part);
  assign part[7:4] = d[0][7:4];
  for(genvar f = 0; f < 2; f++) begin : fb
    for(genvar b = 0; b < 2; b++) begin : beat
      always_ff @(posedge clk or negedge rst_n)
        if(!rst_n) err[f+1][b] <= f == 1;
        else if(en[f]) err[f+1][b] <= d[f][b];
      always_ff @(posedge clk or negedge rst_n)
        if(!rst_n) data[f][b*8+:8] <= 8'(f*2 + b);
        else if(en[f]) data[f][b*8+:8] <= d[f*2+b];
    end
  end
`ifdef OVERLAP
  always @(posedge clk or negedge rst_n)
    if(!rst_n) asc[1][2:1] <= 0; else asc[1][2:1] <= 1;
  always @(posedge clk or negedge rst_n)
`else
  always_ff @(posedge clk or negedge rst_n)
`endif
    if(!rst_n) asc[1][3:2] <= 2'b10;
`ifdef DYNAMIC
    else asc[d[0][1:0]][3:2] <= 0;
`elsif WHOLE
    else asc[1] <= 0;
`else
    else asc[1][3:2] <= d[1][1:0];
`endif
  always_ff @(posedge clk or negedge rst_n)
    if(!rst_n) part[3:0] <= 5; else part[3:0] <= d[0][3:0];
endmodule
module main(
  input clk, rst_n, input [1:0] en, input [3:0][7:0] d,
  output logic [2:1][1:0] err, output logic [15:0] data [0:1],
  output logic [0:3][3:0] asc, output logic [7:0] part);
  child c(.*);
  default clocking @(posedge clk); endclocking
  err_reset: assert property (!rst_n |-> err == 4'b1100);
  data_reset: assert property (
    !rst_n |-> data[0] == 16'h0100 && data[1] == 16'h0302);
  hold: assert property (
    rst_n && !en[1] ##1 rst_n |-> $stable(data[1]) && $stable(err[2]));
  store0: assert property (
    rst_n && en[0] ##1 rst_n |-> data[0] == {$past(d[1]), $past(d[0])});
  store1: assert property (
    rst_n && en[1] ##1 rst_n |-> data[1] == {$past(d[3]), $past(d[2])});
  store_err: assert property (
    rst_n && en[1] ##1 rst_n |-> err[2] == $past(d[1][1:0]));
  asc_reset: assert property (!rst_n |-> asc[1][3:2] == 2);
  asc_store: assert property (
    rst_n ##1 rst_n |-> asc[1][3:2] == $past(d[1][1:0]));
  part_reset: assert property (!rst_n |-> part == {d[0][7:4], 4'd5});
  part_store: assert property (
    rst_n ##1 rst_n |-> part == {d[0][7:4], $past(d[0][3:0])});
  wrong_err: assert property (!rst_n |-> err == 4'b0011);
  wrong_data: assert property (!rst_n |-> data[1] == 16'h0203);
  wrong_hold: assert property (rst_n && !en[1] ##1 1 |-> $stable(data[1]));
  wrong_store: assert property (
    rst_n && en[1] ##1 rst_n |-> data[1] == {$past(d[2]), $past(d[3])});
  wrong_index: assert property (!rst_n |-> asc[2][3:2] == 2);
  wrong_bits: assert property (!rst_n |-> asc[1][1:0] == 2);
  wrong_part: assert property (rst_n ##1 rst_n |-> part == $past(d[0]));
endmodule
