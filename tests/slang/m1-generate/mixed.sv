module main(input wire clk);
  wire y;
  generate
    case (4'hf)
      4'shf: assign y = 1'b1;
      default: assign y = 1'b0;
    endcase
  endgenerate
  p: assert property (@(posedge clk) y);
endmodule
