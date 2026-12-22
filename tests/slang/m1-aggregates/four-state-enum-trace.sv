module main(input bit clk);
  typedef enum logic [1:0] {RUN = 2'b01, RESET = 2'bxz} tag_t;
  tag_t q = RUN;
  tag_t reset = RESET;
  tag_t uninitialized;

  typedef enum logic signed [1:0] {NEG = 2'sb11} signed_t;
  signed_t other = signed_t'(2'sb10);
  signed_t high_z = signed_t'(2'sb1z);

  known: assert property (@(posedge clk) q === RESET);
  unknown: assert property (@(posedge clk) uninitialized === RESET);
endmodule
