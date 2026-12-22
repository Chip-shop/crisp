package helpers;
  bit done;
  function automatic bit unused();
    return done;
  endfunction

  typedef struct packed { bit valid; bit [3:0] data; } result_t;
  function automatic result_t build(input logic [3:0] x);
    logic [3:0] lanes, copy;
    bit spare;
    result_t result;
    for (int i = 0; i < 4; i++) begin
      if (x[i]) lanes[i] = 1;
      else lanes[i] = 0;
    end
    {spare, copy} = {1'b0, lanes};
    for (int i = 0; i < 2; i++)
      result.data[2*i +: 2] = copy[2*i +: 2];
    return result;
  endfunction
endpackage

module main(input logic clk, input logic [3:0] x);
  helpers::result_t y;
  assign y = helpers::build(x);
  lanes: assert property (@(posedge clk) y.data == x && !y.valid);
endmodule

module live(input logic clk);
  uses_done: assert property (@(posedge clk) helpers::done);
endmodule
