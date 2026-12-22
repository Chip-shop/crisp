let inv(x) = !x;
package p;
  let both(x, y = 1'b1) = x && y;
endpackage
interface pair_if;
  bit d;
  let doubled(x) = {x, x};
  wire [1:0] z = doubled(d);
endinterface
module main(input bit clk, a, b);
  let either(bit x, bit y) = (x || y);
  pair_if bus();
  assign bus.d = either(a, inv(b));
  if (1) begin : g
    let test(x) = p::both(x);
    ok: assert property (@(posedge clk) test(bus.z[0]) == (a || !b));
  end
  property same; p::both(a, b) == inv(either(!a, !b)); endproperty
  named: assert property (@(posedge clk) same);
  wrong: assert property (@(posedge clk) p::both(a, b) == either(a, b));
endmodule
