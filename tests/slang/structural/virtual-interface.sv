interface bus;
  bit data;
endinterface
module main(input bit clk);
  bus b();
  virtual bus v = b;
  invalid: assert property (@(posedge clk) !b.data);
endmodule
