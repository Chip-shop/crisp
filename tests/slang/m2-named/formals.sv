module main(input bit clk, a, b, input bit [3:0] v);
  sequence delayed(x, int n = 1);
    x ##n !x;
  endsequence
  property check_it(event ev, sequence s, property p);
    @(ev) s |-> p;
  endproperty
  property equal(bit [2:0] x, untyped y = v[2:0]);
    x == y;
  endproperty
  property low;
    !a;
  endproperty
  property nested; check_it(posedge clk, delayed(a), low); endproperty
  property relay(p); p; endproperty
  property ident(bit x); x |-> x; endproperty
  sequence held(x, int n = 2); x[*n]; endsequence
  property past_delay(int n);
    a |-> nexttime[n] $past(a, n);
  endproperty

  indexed: assert property (@(posedge clk) past_delay(2));
  repeats: assert property (@(posedge clk) held(a || b) |-> a || b);
  forwarded: assert property (@(posedge clk) relay(ident(.x(a))));
  default_ok: assert property (@(posedge clk) equal(v));
  named: assert property (nested);
  inline_arg: assert property (check_it(posedge clk, a ##1 b, b |-> b));
  wrong: assert property (check_it(posedge clk, delayed(b, 2), b));
endmodule
