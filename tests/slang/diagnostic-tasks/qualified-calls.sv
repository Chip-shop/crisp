package checks;
  function automatic logic choose(logic [1:0] v);
    unique case (v)
      2'bx1: return 1;
      2'b00: return 0;
    endcase
    return 0;
  endfunction
endpackage
module main(input bit clk, input logic sel);
  import checks::*;
  wire a = choose(2'b11);
  wire b = choose(2'bx1);
  wire c = (sel === 1'b1) ? choose(2'b00) : choose(2'bx1);
  logic [1:0] flags;
  always_comb begin
    flags = '0;
    for (int i = 0; i < 2; i++) begin
      unique0 if (i == 0) flags[i] = 1;
      else if (i < 2) flags[i] = 0;
      priority if (i == 1) flags[i] = 1;
    end
  end
  result: assert property (@(posedge clk) !a && b && c === (sel !== 1'b1) && flags == 3);
endmodule
