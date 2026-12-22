module main(input wire clk, enable, input wire [1:0] op, input wire [3:0] a,
            output reg [3:0] y, output wire [3:0] z, output wire state);
  reg q = 1'b1;
  wire [3:0] n = a;
  assign z = n;
  assign state = q;
  always_ff @(posedge clk)
    if (enable) q <= !q;
  always_comb begin
    case (op)
      default: y = 4'd0;
      2'd1, 2'd2: if (enable) y = a; else y = 4'd1;
      2'd3: y = 4'd2;
    endcase
  end
  p: assert property (@(posedge clk) z == a);
endmodule

module initialization(input wire clk, enable);
  reg retained = 1'b1;
  reg updated = 1'b1;
  wire driven = 1'b1;

  always_ff @(posedge clk)
    if (enable)
      updated <= retained;

  p_retained: assert property (@(posedge clk) retained);
  p_updated: assert property (@(posedge clk) updated);
  p_driven: assert property (@(posedge clk) driven);
endmodule

module legacy_partial(input wire clk, a, output reg q);
  always @(a)
    if (a)
      q = 1'b1;

  p: assert property (@(posedge clk) !a || q);
endmodule

module blocking_before_nba(input wire clk, d, select,
                           output wire recent, sampled);
  reg blocking_value = 1'b0;
  reg nonblocking_value = 1'b0;

  always_ff @(posedge clk) begin
    if (select) begin : yes
      blocking_value = d;
    end else begin
      blocking_value = !d;
    end
    nonblocking_value <= blocking_value;
  end

  assign recent = blocking_value;
  assign sampled = nonblocking_value;
  p: assert property (@(posedge clk) recent == sampled);
endmodule

module dead_select(input wire clk, input wire [4:0] data, output reg y);
  always_comb begin
    if (1'b0)
      y = data[7];
    else
      y = data[0];
  end
  p: assert property (@(posedge clk) y == data[0]);
endmodule

module signed_case(input wire clk, input wire signed [1:0] op,
                   output reg [2:0] y);
  always_comb case (op)
    -1: y = 3'd1;
    0: y = 3'd2;
    default: y = 3'd3;
  endcase
  p: assert property (@(posedge clk)
    y == (op == -1 ? 3'd1 : op == 0 ? 3'd2 : 3'd3));
endmodule

module ansi_output_initializer(input wire clk, output reg q = 1'b1);
  p: assert property (@(posedge clk) q);
endmodule

module port_redecl_init(clk, q);
  input wire clk;
  output q;
  reg q = 1'b1;
  p: assert property (@(posedge clk) q);
endmodule

// These unselected definitions still contribute syntax IDs, including
// constructs that are out of scope for the selected M1 slice.
module earlier_block_ids(input wire clk, a);
  typedef enum logic [1:0] {first, second} item_t;
  reg loop_value, anonymous_value, named_value, labelled_value;

  always @(posedge clk)
    for (int i = 0; i < 2; i++)
      loop_value <= a;

  always_comb begin
    anonymous_value = a;
  end

  always_comb begin : named
    named_value = a;
  end

  always_comb lbl: begin
    labelled_value = a;
  end
endmodule

module block_id_control(input wire clk, select, a, b, output reg y);
  always_comb begin
    if (select)
      y = a;
    else
      y = b;
  end
  p: assert property (@(posedge clk) y == (select ? a : b));
endmodule

module comb_nba(input wire clk, select, a, b, output reg y);
  always_comb
    if (select)
      y <= a;
    else
      y <= b;
  p: assert property (@(posedge clk) y == (select ? a : b));
endmodule
