checker unused_chk; endchecker module main(input wire clk, input wire stop, a); // retry trigger: retarget when unused checkers are lowered
  wire retained = a;
  // an unsafe nested selector still stops the retry
  bound: assert property (@(posedge clk) accept_on (stop) nexttime[1+2] a);
endmodule
