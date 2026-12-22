module main(input bit clk, rst_n, en, input bit [3:0] d);
  bit [0:1] q;
  bit [1:0] words [3:2];
  for (genvar i = 0; i < 2; i++) begin : lane
    always_ff @(posedge clk or negedge rst_n) begin : update
      if (!rst_n) begin
        q[i] <= i == 0;
        words[i+2] <= 2'(i+1);
      end else if (en) begin
        q[i] <= d[i];
        words[i+2] <= d[i*2+:2];
      end
    end
  end
  reset: assert property (@(posedge clk)
    !rst_n |-> {q,words[3],words[2]} == 6'b10_10_01);
  data: assert property (@(posedge clk)
    rst_n && en ##1 rst_n |-> {words[3],words[2]} == $past(d));
  held: assert property (@(posedge clk)
    rst_n && !en ##1 rst_n |-> q == $past(q));
  wrong: assert property (@(posedge clk) !rst_n |-> q == 2'b01);
endmodule
