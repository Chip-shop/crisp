module main(input bit clk);
  logic [7:0] v;
  logic [3:0] rows [4:3];
  logic [1:0] grid [2:1][0:1];
  logic [3:0] mixed;
  wire [3:0] resolved;
  assign resolved[1:0] = 2'b1z;
  assign resolved[1] = 0;
  wire sel = v[5] === 1'bz;
  assign v[1:0] = sel ? v[5:4] : v[3:2];
  assign v[3:2] = 2'bx1;
  assign v[5:4] = v[7:6];
  assign v[7:6] = 2'bz0;
  assign rows[4][3:2] = v[1:0];
  assign rows[4][1:0] = v[3:2];
  assign rows[3][1:0] = 2'b1z;
  for (genvar i = 1; i <= 2; i++) begin
    assign grid[i][0] = rows[i+2][1:0];
    assign grid[i][1] = rows[i+2][3:2];
  end
  assign mixed[1:0] = v[3:2];
  always_comb mixed[3:2] = v[5:4];
`ifdef OVERLAP
  assign rows[4][2] = 1'b1;
`endif
  tree: assert property (@(posedge clk) v === 8'bz0z0x1z0);
  holes: assert property (@(posedge clk) rows[3] === 4'bxx1z);
  order: assert property (@(posedge clk) {grid[2][1],grid[2][0]} === 4'bz0x1);
  conflict: assert property (@(posedge clk) resolved === 4'bzzxz);
  fields: assert property (@(posedge clk) mixed === 4'bz0x1);
  wrong: assert property (@(posedge clk) rows[3] === 4'bzz1z);
endmodule
