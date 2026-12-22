module main(input bit clk);
  logic [3:0] mem [1:0];
  logic signed [1:0] source = 2'bz1;

  function automatic logic fresh();
    logic value;
    return value;
  endfunction

  initial begin
    mem[0] = source;
    sign_extend: assert (mem[0] === 4'bzzz1);
    empty: assert (mem[1] === 'x);
    local_x: assert (fresh() === 1'bx);
  end

  always @(posedge clk) mem[1] <= mem[0];
  changed: assert property (@(posedge clk) mem[1] !== 4'bzzz1);
endmodule
