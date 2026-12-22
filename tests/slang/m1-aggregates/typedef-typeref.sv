package p;
  typedef enum color_t;
  typedef enum bit {RED, GREEN} color_t;
  typedef type(RED) sample_t;
endpackage
module main(input bit clk, a);
  import p::*;
  typedef enum other_t;
  typedef enum bit {LOW, HIGH} other_t;
  sample_t v;
  assign v = a ? GREEN : RED;
  eq: assert property (@(posedge clk) type(v) == type(color_t));
  diff: assert property (@(posedge clk) type(v) != type(other_t));
  bad: assert property (@(posedge clk) a || type(v) == type(other_t));
  for (genvar i = 0; i < 2; i++) begin : g
    typedef struct s_t;
    typedef struct packed {bit [i:0] data;} s_t;
    s_t x;
    typedef type(x.data) d_t;
    d_t w;
    assign x.data = {(i + 1){a}};
    assign w = x.data;
    p: assert property (@(posedge clk) type(w) == type(x.data) && &w == a);
  end
endmodule
