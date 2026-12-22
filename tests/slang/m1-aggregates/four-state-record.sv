module main(input bit clk, input logic [1:0] i, d);
  typedef enum logic [1:0] {A = 2'bxz, B = 2'b01} e_t;
  typedef enum bit [1:0] {C = 0, D = 2} f_t;
  typedef struct packed {e_t tag; logic [1:0] data;} s_t;
  typedef union packed {s_t s; logic [3:0] raw;} u_t;
  typedef struct {bit done; logic [1:0] data;} t_t;
  e_t a;
  f_t b;
  s_t [1:0] v;
  e_t [1:0] e;
  u_t u;
  t_t m [2:1];
  typedef struct packed {bit [1:0] b; logic [1:0] l;} mixed_t;
  typedef mixed_t bank_t [2];
  bank_t bank;
  bit first = 1;
  always @(posedge clk) begin
    if (first) begin
      init_e: assert (a === 'x && b === C);
      init_s: assert (v === 'x && m[1].data === 'x && !m[1].done);
    end
    first <= 0;
    u.s = '{tag:A, data:d};
    u.raw[1] = 1'bz;
    overlay: assert (u.s.tag === A && u.raw === {2'bxz,1'bz,d[0]});
    v = '{u.s, '{B, d}};
    v[i].data = 2'bzx;
    layout: assert (v[1].tag === A && v[0].tag === B &&
                    v[0].data === (i === 0 ? 2'bzx : d));
    e = '{A,B};
    a = e_t'(e[1]);
    enum_val: assert (a === A && a !== B && $isunknown(a == A) && (B inside {B}));
    unique case (a)
      A: b = D;
      default: b = C;
    endcase
    matched: assert (b == D);
    a = i[0] ? A : B;
    merge: assert (!$isunknown(i[0]) || a === 2'bxx);
    bank[1] = 4'bz11z;
    bank[i].b[1] = 1;
    mixed: assert (bank[1].b == (i === 1 ? 3 : 1) && bank[1].l === 2'b1z);
    m[1] = '{1'b1, d};
    m[i].data = 'z;
    m[3].done = 0;
    m[2'bxx].done = 0;
    unpacked_val: assert (m[1].done && m[1].data === (i === 1 ? 2'bzz : d));
    if (i === 0 || $isunknown(i))
      oob: assert (m[i].data === 'x && !m[i].done && m[3].data === 'x);
  end
endmodule
