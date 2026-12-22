typedef logic [3:0] shad_t;

module child #(parameter int W = 8) (a, b, c, o);
  typedef logic [7:0] cbyte_t;
  typedef cbyte_t calias_t;
  typedef logic [W-1:0] cw_t;
  input cbyte_t a;
  input calias_t b;
  input cw_t c;
  output logic [7:0] o;
  assign o = a ^ b ^ c;
endmodule

module main(input bit clk, input logic [7:0] x, output logic [7:0] y);
  typedef logic [7:0] byte_t;
  typedef byte_t alias2_t;
  typedef bit signed [7:0] sbyte_t;
  typedef logic [7:0] shad_t;
  typedef byte_t [1:0] pair_t;
  typedef logic [7:0] mem_t [0:1];
  localparam byte_t LP = 8'h3c;

  byte_t v = 8'h00;
  wire byte_t w = byte_t'(x);
  alias2_t v2;
  shad_t sh;
  pair_t pr;
  sbyte_t sv = 8'sh00;
  mem_t m;

  assign v2 = byte_t'(x);
  assign sh = x;
  assign pr = {x, LP};

  child #(.W(8)) u(.a(x), .b(x), .c(LP), .o(y));

  bit seen = 1'b0;
  always @(posedge clk) begin
    seen <= 1'b1;
    v <= w;
    sv <= sbyte_t'(8'hff);
    m[0] <= x;
    m[1] <= LP;
  end

  // Width-exact checks ({x | ~x} catches both narrowing and widening) + value checks.
  p_width: assert property (@(posedge clk)
    {v | ~v} == 8'hFF && {w | ~w} == 8'hFF && {v2 | ~v2} == 8'hFF &&
    {sv | ~sv} == 8'hFF && {sh | ~sh} == 8'hFF &&
    {{pr} | ~{pr}} == 16'hFFFF && {m[0] | ~m[0]} == 8'hFF &&
    w == x && v2 == x && sh == x && pr == {x, LP});
  p_mem: assert property (@(posedge clk) !seen || (m[1] == LP));
  p_child: assert property (@(posedge clk) y == LP);
  p_signed: assert property (@(posedge clk) sbyte_t'(8'hff) < sbyte_t'(8'd0));
  p_bad: assert property (@(posedge clk) v == 8'h00);
endmodule
