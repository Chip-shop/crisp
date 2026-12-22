module stage #(parameter string NAME = "fifo")(input bit clk, d, output bit q);
  initial $display("stage %s", NAME);
  if (NAME == "pipe") begin
    always @(posedge clk) begin
      $write("%t %s %b", $time, NAME, d);
      q <= d;
      $strobe("saved %b", q);
    end
  end
  name_ok: assert property (@(posedge clk) NAME == "pipe");
  wrong: assert property (@(posedge clk) NAME != "pipe" || d);
endmodule

module main(input bit clk, d);
  bit q;
  stage #(.NAME("pipe")) u(clk, d, q);
  captured: assert property (@(posedge clk) d |=> q);
endmodule

module effect;
  int n;
  initial $display("%d", n++);
endmodule

module nested;
  int n;
  initial $write("%d", 1 + n++);
endmodule

module runtime;
  string name = "pipe";
  initial $display("%s", name);
endmodule
