primitive test_udp(q, d);
  output q;
  input d;
`ifdef EDGE
  reg q;
  table
    r : ? : 1;
    f : ? : 0;
  endtable
`else
  table
    0 : 0;
    1 : x;
  endtable
`endif
endprimitive
module main(input bit d, output wire q);
  test_udp u(q, d);
endmodule
