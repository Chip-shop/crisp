// Reset arms of CVA6 and openc910: nested loops, constant conditions, and part
// selects that cover their register
module main(input clk, rst_n, clear, input [1:0] i, input j, input [3:0] d);
  parameter bit H = 0;
  typedef struct packed { logic v; logic [2:0] c; } e_t;
  e_t q [4][2];
  logic [2:0][1:0][3:0] m;
  logic [4:0] s;
  logic [3:0] h;
  always_ff @(posedge clk or negedge rst_n)
    if(!rst_n) begin
      for(int unsigned a = 0; a < 4; a++)
        for(int unsigned b = 0; b < 2; b++) begin
`ifdef PARTIAL
          if(a != 3)
`endif
          q[a][b] <= 4'(a * 2 + b);
        end
      if(H) h <= '0;
    end else if(clear) begin
      for(int a = 0; a < 4; a++) for(int b = 0; b < 2; b++) q[a][b].v <= 1'b0;
    end else
      q[i][j] <= d;
  always_ff @(posedge clk or negedge rst_n)
    if(!rst_n) begin
      for(int a = 0; a <= 2; a++) for(int b = 0; b <= 1; b++) m[a][b] <= 4'(a * 3 + b);
    end else
      m[2][j] <= d;
  always @(posedge clk or negedge rst_n)
    if(!rst_n) s[4:0] <= 5'd21; else s[4:0] <= {1'b0, d};
  for(genvar a = 0; a < 4; a++) for(genvar b = 0; b < 2; b++)
    unpacked: assert property (@(posedge clk) !rst_n |-> q[a][b] == a * 2 + b);
  for(genvar a = 0; a < 3; a++) for(genvar b = 0; b < 2; b++)
    packed_array: assert property (@(posedge clk) !rst_n |-> m[a][b] == a * 3 + b);
  vector: assert property (@(posedge clk) !rst_n |-> s == 21);
  wrong_order: assert property (@(posedge clk) !rst_n |-> q[2][1] == 4);
  wrong_vector: assert property (@(posedge clk) s == 21);
endmodule
