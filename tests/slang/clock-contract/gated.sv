module RstSync(input clk_i, input rstn_i, input clk_en, input te,
               output clk_o, output rstn_o);
  localparam RST_DELAY = 2;
  localparam CLK_DELAY = 2;
  logic [RST_DELAY + CLK_DELAY - 1 : 0] rst_delay_reg;
  always_ff @(posedge clk_i or negedge rstn_i) begin
    if (~rstn_i)
      rst_delay_reg <= '0;
    else
      rst_delay_reg <= {rst_delay_reg[RST_DELAY + CLK_DELAY - 2 : 0], 1'b1};
  end
  assign rstn_o = rst_delay_reg[RST_DELAY - 1];
  logic clk_en_int;
  assign clk_en_int = clk_en & rst_delay_reg[CLK_DELAY + RST_DELAY - 1];
  ClockGate icg(.clk_i(clk_i), .enable(clk_en_int), .te(te), .clk_o(clk_o));
endmodule

module ClockGate(input clk_i, input enable, input te, output clk_o);
  logic en_latch;
  always_latch begin
    if (!clk_i) begin
`ifdef BAD_GATE
      en_latch = enable & te;
`else
      en_latch = enable | te;
`endif
    end
  end
  assign clk_o = en_latch & clk_i;
endmodule

module gated(input wire clk_i, rst_ni, test_enable_i, data);
  wire gclk, synced;
  wire core_reset = ~(test_enable_i ? rst_ni : synced);
  p_env1: assert property (@(posedge clk_i) !test_enable_i);
  reg q;
  always @(posedge gclk or posedge core_reset)
    if (core_reset) q <= 0; else q <= data;

  RstSync sync(.clk_i(clk_i), .rstn_i(rst_ni), .clk_en(1'b1),
               .te(test_enable_i), .clk_o(gclk), .rstn_o(synced));

  bit first = 1;
  always @(posedge clk_i) first <= 0;
  p_initial_two: assert property (@(posedge clk_i) first |-> (!rst_ni ##1 !rst_ni));
  p_env2: assert property (@(posedge clk_i) rst_ni ##1 !rst_ni |=> !rst_ni);
  p_released: cover property (@(posedge clk_i)
    !rst_ni ##1 !rst_ni ##1 rst_ni [*5] ##1 q);
  p_clear: assert property (@(posedge clk_i) !rst_ni |-> !q);
  p_gated: assert property (@(posedge gclk) rst_ni |-> $onehot0({data, test_enable_i}))
    else $fatal(1, "gate");

  wire child_clk;
  bit request = 0;
  always @(posedge clk_i) request <= data;
`ifdef BAD_ENABLE
  ClockGate child(gclk, data, test_enable_i, child_clk);
`else
  ClockGate child(gclk, request, test_enable_i, child_clk);
`endif
  // False while closed. The parent and child must both admit the sample.
  p_child: assert property (@(posedge child_clk) request && rst_ni);
  bit [0:1] lane;
  for (genvar i = 0; i < 2; ++i) begin : slices
    always_ff @(posedge child_clk or negedge rst_ni)
      if (!rst_ni) lane[i] <= 0; else lane[i] <= 1;
  end
  p_slices: assert property (@(posedge clk_i) !rst_ni |-> lane == 0);
  c_child: cover property (@(posedge clk_i) lane == 3);
`ifdef BAD_HISTORY
  p_history: assert property (@(posedge clk_i) $past(data));
`endif
`ifdef GATE_DATA
  wire illegal_data = gclk;
`endif
`ifdef GATE_DELAY
  p_delay: assert property (@(posedge gclk) q |=> data);
`endif
endmodule
