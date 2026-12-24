module main(input [7:0] d);
  typedef struct packed { logic [2:0] a; logic b, c; } struct_t;
  typedef union packed { logic [4:0] raw; struct_t st; } union_t;
  union_t u;
  always_comb begin
    u = 5'h10;
    // takes d[0], not d != 0
    u.st.b = d;
  end
  member: assert final (u.raw == {3'b100, d[0], 1'b0});
endmodule
