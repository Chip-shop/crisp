// A pipeline in one array: a continuous assignment drives the first element
// and an asynchronously reset register each of the others.
module pipe(input clk, rst_n, input en, input [7:0] d);
  localparam N = 2;
  logic [0:N][7:0] p;
  logic [N:0] v;
  logic [7:0] u [0:N];
`ifdef PROCESS
  always_comb begin
    p[0] = d;
    v[0] = en;
    u[0] = d;
  end
`else
  assign p[0] = d, v[0] = en, u[0] = d;
`endif
  for(genvar i = 0; i < N; i++)
    always_ff @(posedge clk or negedge rst_n)
      if(!rst_n) begin
        p[i+1] <= '1; v[i+1] <= 0; u[i+1] <= 8'(i);
      end else begin
        p[i+1] <= p[i]; v[i+1] <= v[i]; u[i+1] <= u[i];
      end
  first: assert property (@(posedge clk) p[0] == d && v[0] == en && u[0] == d);
  reset: assert property (@(posedge clk) !rst_n |-> p[1:2] == 16'hffff && v[2:1] == 0 && u[2] == 1);
  stages: assert property (@(posedge clk) rst_n [*2] ##1 rst_n |-> p[2] == $past(d, 2) && u[2] == $past(d, 2) && v[2] == $past(en, 2));
  wrong_stage: assert property (@(posedge clk) p[1] == p[2]);
  wrong_reset: assert property (@(posedge clk) !rst_n |-> u[1] == 1);
endmodule
module main(input clk, rst_n, input en, input [7:0] d); pipe c(.*); endmodule
