module main(input bit clk, input logic signed [3:0] i, input logic [69:0] big);
  logic [2:0] v = 3'bz10;
  logic [0:2] a = 3'bz10;
  bit [2:0] b = 3'b111;
  logic [2:0] m [2:1];
  bit [2:0] bm [-1:1];
  logic [2:0] t;
  logic [0:2] u;
  logic r, tmp;

  always @(posedge clk) begin
    t = v;
    u = a;
    m[1] = v;
    m[2] = a;
    bm[0] = 7;
    tmp = v[i];
    r <= tmp;
    t[i +: 2] = 2'b11;
    u[i -: 2] = 2'b11;
    m[i] = 3'b001;
    bm[i] = 0;

    if (i === 3 || $isunknown(i)) begin
      invalid: assert (v[i] === 1'bx && tmp === 1'bx &&
                      !bit'(tmp) && !bit'(v[i]) && !b[i]);
      words: assert (m[i] === 'x && bm[i] == 0);
      store: assert (t === v && m[1] === v && m[2] === a && bm[0] == 7);
    end
    if ($isunknown(i))
      unknown: assert (u === a && v[i -: 2] === 'x && a[i +: 2] === 'x);
    if (i === 2) begin
      upper: assert (v[i +: 2] === 2'bxz && a[i +: 2] === 2'b0x && t === 3'b110);
      valid: assert (m[2] === 3'b001 && m[1] === v && v[i] === 1'bz);
    end
    if (i === 0)
      lower: assert (v[i -: 2] === 2'b0x && a[i -: 2] === 2'bxz && u === 3'b110);
    if (i === -1)
      negative: assert (t === 3'bz11 && v[i] === 1'bx && v[i +: 2] === 2'b0x &&
                       m[i] === 'x);
    if (big[69] === 1'b1) begin
      t = v;
      t[big] = 1;
      huge: assert (v[big] === 1'bx && m[big] === 'x && t === v);
    end
  end
  history: assert property (@(posedge clk) r === $past(v[i]));
  masked: cover property (@(posedge clk) i === 'z && $past(i) === 'x);
  hit: cover property (@(posedge clk) i === 3 && $past(i) === 3 && r === 1'bx);
endmodule
