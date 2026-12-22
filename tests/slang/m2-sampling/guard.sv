module main(input bit clk, req, input wire rst);
  reg first = 1;
  bit seen;
  always @(posedge clk) begin
    first <= 0;
    seen <= req && !rst;
  end
  always @(posedge clk) begin
    if (!first && !$past(rst) && $past(req)) begin
      p_seen: assert (seen);
      p_current: assert (req);
    end
    if (!first && $past(req && !rst)) p_wrong: assert (!seen);
  end
endmodule

module rearmed(input bit clk, x, rst);
  bit first = 1;
  always @(posedge clk) begin
    first <= 0;
    if (rst) first <= 1;
  end
  always @(posedge clk) if (!first && $past(x)) assert (x);
endmodule

module low(input bit clk, x);
  bit first = 0;
  always @(posedge clk) first <= 0;
  always @(posedge clk) if (!first && $past(x)) assert (x);
endmodule

module disjunction(input bit clk, c, x);
  bit first = 1;
  always @(posedge clk) first <= 0;
  always @(posedge clk) if ((!first || c) && $past(x)) assert (x);
endmodule

module cold_wire(input wire clk, x);
  always @(posedge clk) if ($past(x)) assert (x);
endmodule

module cold_bit(input bit clk);
  bit x = 1;
  always @(posedge clk) if ($past(x)) assert (!x);
endmodule

module depth(input bit clk, x);
  bit first = 1;
  always @(posedge clk) first <= 0;
  always @(posedge clk) if (!first && $past(x, 2)) assert (x);
endmodule

module mixed(input bit clk, other, x);
  bit first = 1;
  always @(posedge other) first <= 0;
  always @(posedge clk) if (!first && $past(x)) assert (x);
endmodule

module blocking(input bit clk, x);
  bit first = 1, q;
  always @(posedge clk) first <= 0;
  always @(posedge clk) begin
    q = x;
    if (!first && $past(q)) assert (q);
  end
endmodule
