module main(input bit clk, input logic [1:0] a);
  bit [1:0] plain, zmatch, xmatch, member;
  always_comb begin
    unique0 case (a)
      2'bxz: plain = 1;
      default: plain = 0;
      2'bzz: plain = 2;
    endcase
    casez (a)
      2'b00: zmatch = 1;
      2'bx?: zmatch = 2;
      default: zmatch = 0;
    endcase
    casex (a)
      2'b11: xmatch = 1;
      2'b00: xmatch = 2;
      default: xmatch = 0;
    endcase
    case (a) inside
      [2'd0:2'd2]: member = 1;
      2'b?1: member = 2;
      default: member = 0;
    endcase
  end
  wire [7:0] choices = {plain, zmatch, xmatch, member};
  selector_z: assert property (@(posedge clk) a === 2'bzz |-> choices == 8'b10_01_01_00);
  selector_x: assert property (@(posedge clk) a === 2'bxz |-> choices == 8'b01_10_01_00);
  exact_x: assert property (@(posedge clk) a === 2'bx1 |-> choices == 8'b00_10_01_10);
  priority_match: assert property (@(posedge clk) a === 2'b01 |-> choices == 8'b00_00_00_01);
  initial begin
    hit: assert ((2'bx1 inside {[2'd0:2'd2], 2'b?1}) === 1'b1);
    ambiguous: assert ((2'bx0 inside {[2'd0:2'd2], 2'b?1}) === 1'bx);
    miss: assert ((2'b00 inside {2'b?1, [2'd1:2'd3]}) === 1'b0);
    lhs: assert ((2'bz1 inside {2'b01}) === 1'bx);
    rhs: assert ((2'b01 inside {2'bz1}) === 1'b1);
    bounded: assert ((2'd2 inside {[2'd1:2'd2]}) === 1'b1);
  end
endmodule
