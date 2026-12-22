module main(input bit clk, input logic [7:0] data);
  typedef logic [3:0][1:0] lanes_t;
  function automatic lanes_t rotate(lanes_t v, integer shift);
    lanes_t tmp;
    for (int i = 0; i < 4; i++)
      tmp[(i + shift) % 4] = v[i];
    return tmp;
  endfunction
  function automatic logic [3:0] initialized();
    bit [1:0] two;
    logic [1:0] four;
    two[0] = 1;
    four[0] = 1;
    return {two, four};
  endfunction
  wire [3:0] defaults = initialized();
  zero: assert property (@(posedge clk) defaults[3:2] == 2'b01);
  unknown: assert property (@(posedge clk) defaults[1:0] === 2'bx1);
  known: assert property (@(posedge clk) defaults[1:0] === 2'b01);
  wire [7:0] first = rotate(data, 1);
  wire [7:0] second = rotate(data, 2);
  order: assert property (@(posedge clk) first === {data[5:0],data[7:6]});
  again: assert property (@(posedge clk) second === {data[3:0],data[7:4]});
  wrong: assert property (@(posedge clk) first === second);
endmodule
