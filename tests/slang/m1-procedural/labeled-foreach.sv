module owns_iterator(input bit clk, input bit [3:0] data);
  always @(posedge clk)
    check_all: foreach (data[i]) assert (data[i]);
endmodule
