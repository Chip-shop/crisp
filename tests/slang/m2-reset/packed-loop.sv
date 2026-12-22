module main(input bit clk, rst_n);
  logic [1:3][1:0] q;
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      for (int i = 1; i <= 3; i++) begin
`ifdef PARTIAL
        if (i != 3)
`endif
        if (i == 2) q[i] <= 2'bxz;
        else q[i] <= 2'(i);
      end
    end else q <= '0;
  end
  image: assert property (@(posedge clk) rst_n || q === 6'b01xz11);
  wrong: assert property (@(posedge clk) rst_n || q === 6'b11xz01);
endmodule
