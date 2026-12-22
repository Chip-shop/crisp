module leaf #(parameter INDEX = 0)(output wire value);
  assign value = INDEX == 1;
endmodule

module generated(input wire clk);
  wire [1:0] pair;
  for (genvar i = 0; i < 2; i++) begin : g
    leaf #(.INDEX(i)) u(.value(pair[i]));
    bound: assert property (@(posedge clk) pair[i] == (i == 1));
  end
  for (genvar i = 0; i < 0; i++) begin : empty
    wire unused;
  end
  different: assert property (@(posedge clk) pair == 2'b10);
endmodule

module descending(input wire clk);
  for (genvar i = 3; i > 0; i--) begin : g
    localparam int OFFSET = i - 2;
    signed_index: assert property (@(posedge clk) (OFFSET < 0) == (i == 1));
  end
endmodule

module exits(input wire clk, input wire skip, input wire stop);
  logic [3:0] count;
  always_comb begin
    count = 0;
    for (int i = 0; i < 2; i++) begin
      for (int j = 0; j < 3; j++) begin
        if (stop) break;
        if (skip) continue;
        count = count + 1;
      end
    end
  end
  path: assert property (@(posedge clk) count == ((stop || skip) ? 0 : 6));
  reachable: assert property (@(posedge clk) count == 0);
endmodule

module constant_guard(input wire clk);
  logic [3:0] r;
  always_comb begin
    r = 0;
    for (int i = 0; 1; i++) begin
      if (i == 3) break;
      r = r + 1;
    end
  end
  n: assert property (@(posedge clk) r == 3);
endmodule

module variable_guard(input wire clk, input wire en);
  logic [3:0] r;
  always_comb begin
    r = 0;
    for (int i = 0; i == 0 || (en && i < 3); i++)
      r = r + 1;
  end
  n: assert property (@(posedge clk) r != 0);
endmodule
