package counters;
  int count;
  function int next_count();
    return ++count;
  endfunction
endpackage

module main(output int y);
  assign y = counters::next_count();
endmodule
