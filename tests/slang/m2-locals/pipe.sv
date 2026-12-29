module stage(input logic clk, rst, v_in, input logic [7:0] d_in,
             output logic v_out, output logic [7:0] d_out);
  always_ff @(posedge clk) begin
    v_out <= rst ? 1'b0 : v_in;
`ifdef BUG
    d_out <= rst ? 8'd0 : ~d_in;
`else
    d_out <= rst ? 8'd0 : d_in;
`endif
  end
endmodule

module main(input logic clk, other_clk, rst, v_in, input logic [7:0] d_in,
            output logic v_out, output logic [7:0] d_out);
  stage u(clk, rst, v_in, d_in, v_out, d_out);

  property p_pipe_capture;
    logic [7:0] cap;
`ifdef WRONG_CLOCK
    @(posedge other_clk) disable iff (rst)
`else
    @(posedge clk) disable iff (rst)
`endif
      (v_in, cap = d_in) |=> (v_out && d_out == cap);
  endproperty
  a_pipe: assert property (p_pipe_capture);

  property delayed(logic [7:0] data);
    logic [7:0] cap;
    @(posedge clk) disable iff (rst)
      1 ##[1:2] (v_in, cap = data) |=> d_out == cap;
  endproperty
  same: assert property (delayed(d_in));
  wrong: assert property (delayed(~d_in));
endmodule

module low(input logic clk, rst_n, v_in, input logic [7:0] d_in,
           output logic v_out, output logic [7:0] d_out);
  stage u(clk, !rst_n, v_in, d_in, v_out, d_out);
  bit [7:0] second;
  always_ff @(posedge clk) second <= d_out;

  property capture;
    logic [7:0] cap;
`ifdef REG_RESET
    @(posedge clk) disable iff (second == 0)
`else
    @(posedge clk) disable iff (!rst_n)
`endif
      (v_in, cap = d_in) |=> (v_out && d_out == cap);
  endproperty
  property two_cycles;
    logic [7:0] cap;
    @(posedge clk) disable iff (!rst_n)
      (v_in, cap = d_in) ##2 1 |-> second == cap;
  endproperty
  a_pipe: assert property (capture);
  a_two: assert property (two_cycles);
endmodule
