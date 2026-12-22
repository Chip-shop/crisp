module dynamic_item(input bit v, input logic pattern, output bit y);
  always_comb casez (v)
    pattern: y = 1;
    default: y = 0;
  endcase
endmodule

module effects(input bit v, output bit y, touched);
  function automatic bit mark(output bit flag);
    flag = 1;
    return 1;
  endfunction
  always_comb begin
    touched = 0;
    case (v)
      0: y = 1;
      mark(touched): y = 0;
    endcase
  end
endmodule
