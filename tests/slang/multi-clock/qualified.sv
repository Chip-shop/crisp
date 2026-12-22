module main(input logic d);
  typedef enum logic {Even, Odd} phase_t;
  phase_t phase;
  always_comb begin
    phase = phase_t'(d);
    unique case (phase)
      Even: assert (!d);
      Odd: assert (d);
      default: ;
    endcase
    unique case (d)
      1'b0: ;
      1'b1: ;
    endcase
  end
endmodule
