module main(input bit clk, valid);
  initial begin
    depth: assert (1) else begin
      $error("bad depth at %t", $time);
    end
  end
  check_valid: assert property (@(posedge clk) valid)
    begin
      $info("valid");
      $write("%b", valid);
    end
    else begin
      $display("invalid at %t", $time);
      $warning("%s", $sformatf("valid=%b", valid));
    end
endmodule

module invalid(input bit clk, valid);
  int count;
  check_valid: assert property (@(posedge clk) valid)
`ifdef UPDATE
    $display("%d", count++);
`elsif FINISH
    else $finish;
`else
    else begin
      $error("invalid");
      count = 1;
    end
`endif
endmodule
