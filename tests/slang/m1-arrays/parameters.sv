package regs;
  typedef struct packed { bit en; bit [2:0] mask; } perm_t;
  parameter perm_t perms [3:2] = '{'{1, 3}, '{0, 5}};
  parameter bit [3:0] table_a [2:3] = '{4'h1, 4'h7};
  parameter bit [3:0] matrix [1:0][3:2] =
    '{0: '{2: 4'h6, default: 4'h8}, 1: '{4'h9, 4'ha}};
endpackage

module main(input bit clk, i);
  wire [1:0] idx = {1'b1, i};
  localparam bit [3:0] copy [1:0][3:2] = regs::matrix;
  wire [3:0] first = copy[0][3];
  fixed: assert property (@(posedge clk)
    regs::perms[3].en && regs::table_a[2] == 1 && first == 8);
  ascending: assert property (@(posedge clk)
    regs::table_a[idx] == (i ? 7 : 1));
  descending: assert property (@(posedge clk)
    regs::perms[idx].mask == (i ? 3 : 5) && regs::perms[idx].en == i);
  nested: assert property (@(posedge clk)
    regs::matrix[i][idx] == (i ? 9 : 6));
endmodule
