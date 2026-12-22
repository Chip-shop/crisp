module invert #(parameter int N = 1)
  (input wire [N-1:0] a, output wire [N-1:0] y);
  assign y = ~a;
endmodule

module main(input bit clk, input wire [3:0] a, output wire [3:0] y);
  invert u(.*);
  defparam u.N = 4;
  wide: assert property (@(posedge clk) y == ~a);
  final begin end
  final begin
    $display("result %h", y);
    $info("done");
  end
endmodule

module stateful;
  int count;
  final $display("count %d", count++);
endmodule
