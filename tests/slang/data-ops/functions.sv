module main(input bit clk, input bit [4:0] v, input bit b, input bit [2:0] grant, pair);
  typedef struct packed { bit valid; bit [4:0] data; } word_t;
  wire [31:0] count = $countones(v);
  wire hot = $onehot(v);
  wire sparse = $onehot0(v);
  wire [31:0] lg = $clog2(v);
  wire known = !$isunknown(v);
  wire [31:0] width = $bits(word_t);
  valid: assume property (@(posedge clk) $onehot0(grant));
  two: assume property (@(posedge clk) $countones(pair) == 2);
  nonzero: assume property (@(posedge clk) $onehot({b, grant}));

  property count_matches;
    @(posedge clk) $countones(v) == v[0]+v[1]+v[2]+v[3]+v[4];
  endproperty
  sum: assert property (count_matches);
  exactly: assert property (@(posedge clk) hot == (count == 1) && $onehot(v) == hot);
  at_most: assert property (@(posedge clk) sparse == (count <= 1) && $onehot0(v) == sparse);
  constrained: assert property (@(posedge clk) $countones(grant) <= 1);
  unique_grant: assert property (@(posedge clk) b == (grant == 0));
  remaining: assert property (@(posedge clk) $onehot(~pair));
  history: assert property (@(posedge clk) 1'b1 |=> $past($countones(v)) == $past(count));
  scalar: assert property (@(posedge clk) $onehot(b) == b && $onehot0(b));
  size: assert property (@(posedge clk) width == 6 && $bits(v) == 5 && $clog2(17) == 5);
  log: assert property (@(posedge clk)
    lg == (v <= 1 ? 0 : v <= 2 ? 1 : v <= 4 ? 2 : v <= 8 ? 3 : v <= 16 ? 4 : 5));
  binary: assert property (@(posedge clk) known && !$isunknown(b));
  bad_count: assert property (@(posedge clk) count < 5);
  bad_grant: assert property (@(posedge clk) $onehot(grant));
  bad_log: assert property (@(posedge clk) lg < 5);
endmodule
