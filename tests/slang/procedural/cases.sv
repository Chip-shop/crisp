module main(input bit clk, input bit [2:0] i, input logic [3:0] v);
  bit [1:0] z, x, r;
  bit hit, flag, selected;
  function automatic bit flip(inout bit f);
    f = !f;
    return f;
  endfunction
  always_comb begin
    casez (v)
      4'bx???: z = 3;
      default: z = 0;
      4'b1z?0: z = 1;
      4'b11??: z = 2;
    endcase
    casex (v)
      4'bx1z?: x = 1;
      4'd2, 4'd3: x = 2;
      default: x = 0;
    endcase
    case (v) inside
      4'd1, [4'd3:4'd6]: r = 1;
      4'b?1x0: r = 2;
      default: r = 0;
    endcase
    // Even out of bounds, the selector is a single binary choice.
    case (v[i]) inside
      1'b0: hit = 1;
      1'b1: hit = 1;
      default: hit = 0;
    endcase
    flag = 0;
    case (flip(flag)) inside
      1'b0: selected = 0;
      1'b1: selected = 1;
      default: selected = 0;
    endcase
  end
  once: assert property (@(posedge clk) flag && selected);
  exhaustive: assert property (@(posedge clk) hit);
  only_z: assert property (@(posedge clk)
    z == (v[3] && !v[0] ? 1 : v >= 12 ? 2 : 0));
  both: assert property (@(posedge clk)
    x == (v[2] ? 1 : v == 2 || v == 3 ? 2 : 0));
  ranges: assert property (@(posedge clk)
    r == (v == 1 || (v >= 3 && v <= 6) ? 1 : v[2] && !v[0] ? 2 : 0));
  last_wins: assert property (@(posedge clk) v != 12 || z == 2);
  no_overlap: assert property (@(posedge clk) v != 4 || r == 2);
endmodule
