module main(input bit clk, rst_n, input bit [1:0] d);
  wire [1:0] q;
  for (genvar i = 0; i < 2; ++i) begin : lane
    if (1) begin : gen_reg
      bit storage;
      always_ff @(posedge clk or negedge rst_n)
        if (!rst_n) storage <= 0;
        else        storage <= d[i];
      assign q[i] = storage;
    end
  end
  reset: assert property (@(posedge clk) !rst_n |-> q == 0);
  data: assert property (@(posedge clk) rst_n ##1 rst_n |-> q == $past(d));
endmodule
