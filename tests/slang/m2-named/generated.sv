module main(input wire clk, input bit [1:0] a);
  for(genvar i=0;i<2;i=i+1) begin : g
    property selected; a[i]; endproperty
    check: assert property (@(posedge clk) selected);
  end
endmodule
