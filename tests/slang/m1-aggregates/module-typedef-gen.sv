module main(input bit clk, input logic [7:0] x);
  typedef logic [1:0] w_t;
  w_t outer_v = 2'd0;
  always @(posedge clk) outer_v <= x[1:0];

  if(1) begin : g
    typedef logic [5:0] w_t;
    w_t inner_v;
    assign inner_v = x[5:0];
    p_if: assert property (@(posedge clk)
      {inner_v | ~inner_v} == 6'h3F && inner_v == x[5:0]);
  end

  for(genvar i = 0; i < 2; ++i) begin : gi
    typedef logic [i+3:0] w_t;
    w_t lv;
    assign lv = x[i+3:0];
    p_for: assert property (@(posedge clk)
      {lv | ~lv} == {(i+4){1'b1}} && lv == x[i+3:0]);
  end

  p_outer: assert property (@(posedge clk) {outer_v | ~outer_v} == 2'h3);
  p_bad: assert property (@(posedge clk) outer_v == 2'd0);
endmodule
