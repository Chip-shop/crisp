module main(input bit clk, input bit [7:0] x, input bit [2:0] i, input bit b);
  typedef struct packed { bit [2:0] hi; bit [4:0] lo; } word_t;
  typedef union packed { word_t fields; bit [7:0] bits; } view_t;
  word_t s;
  view_t u;
  bit [7:0] expected;
  bit [3:0] a [3:0], copy [0:3], src [1:0];
  always_comb begin
    s = x;
    s[6:3] = 4'ha;
    s[i] = b;
    expected = {x[7],4'ha,x[2:0]};
    expected[i] = b;
    u = 0;
    u[7] = b;
    u[1 +: 3] = x[2:0];
    u[{i[1:0],1'b0} +: 2] = 2'b11;
    src[1] = x[7:4];
    src[0] = x[3:0];
    a = '{default:4'hf};
    a[3:2] = src[1:0];
    copy = '{default:0};
    copy[2:3] = a[3:2];
  end
  record: assert property (@(posedge clk) {s.hi,s.lo} == expected);
  overlay: assert property (@(posedge clk)
    u.bits == ({b,3'b0,x[2:0],1'b0} | (8'd3 << {i[1:0],1'b0})));
  slice: assert property (@(posedge clk) {a[3],a[2],a[1],a[0]} == {x,8'hff});
  direction: assert property (@(posedge clk) {copy[2],copy[3]} == x);
  wrong: assert property (@(posedge clk) s == x);
  wrong_slice: assert property (@(posedge clk) copy[2] == x[3:0]);
endmodule
