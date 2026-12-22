module main(input bit clk, en, input bit [3:0] a, b);
  wire [3:0] prod, sum, parity, nprod, nsum, nparity, copy, fan, inv;
  and  g[3:0](prod, a, b, en);
  nand h[0:3](nprod, a, b, en);
  or   i[5:2](sum, a, b);
  nor  j[2:5](nsum, a, b);
  xor  k[3:0](parity, a, b);
  xnor l[3:0](nparity, a, b);
  buf  m[3:0](copy, fan, a);
  not  n[0:3](inv, b);

  products: assert property (@(posedge clk)
    prod == (a & b & {4{en}}) && nprod == ~prod);
  sums: assert property (@(posedge clk) sum == (a | b) && nsum == ~sum);
  parities: assert property (@(posedge clk)
    parity == (a ^ b) && nparity == ~parity);
  outputs_ok: assert property (@(posedge clk) copy == a && fan == a && inv == ~b);
  wrong: assert property (@(posedge clk) prod == sum);
endmodule
