module main(input logic clk, input logic [3:0] bus);
  localparam logic [3:0] PATTERN = 4'b01xz;
  logic x;
  reg r;
  bit loaded, low;
  logic [3:0] word = PATTERN;
  logic [3:0] declared = word;
  logic [3:0] partial;
  logic q, tmp = 1'b1, captured = 1'b0;
  logic [3:0] snapshot;

  initial begin
    logic_x: assert (x === 1'bx);
    reg_x: assert (r === 1'bx);
    bit_zero: assert (loaded === 1'b0);
    snapshot = word;
    word[1:0] = 2'bzx;
    partial[1:0] = 2'b10;
    overlay: assert (word === 4'b01zx);
    declaration: assert (declared === PATTERN);
    before_write: assert (snapshot === PATTERN);
    partial_x: assert (partial === 4'bxx10);
    distinct: assert (word[0] !== word[1]);
    known_one: assert (word);
    low = snapshot;
    truncate_z: assert (!low);
    low = word;
    truncate_x: assert (!low);
    low = 4'bxxz1;
    truncate_one: assert (low);
    bad_x: assert (x);
  end

  always @(posedge clk) begin
    tmp = x;
    captured <= tmp;
    if (!loaded)
      q <= bus[0];
    loaded <= 1;
    if (loaded) begin
      held_z: assert (q === 1'bz);
      through_tmp: assert (captured === 1'bx);
      bad_z: assert (q);
    end
  end

  source: assume property (@(posedge clk) bus === (loaded ? 4'b1000 : PATTERN));
  stable_copy: assert property (@(posedge clk) snapshot === PATTERN);
endmodule
