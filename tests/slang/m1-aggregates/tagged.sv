module main(input bit clk, en, input bit [3:0] d);
  typedef struct packed { bit flag; bit [2:0] data; } pair_t;
  typedef union tagged { void None; bit [1:0] Short; pair_t Pair; } item_t;
  item_t item;
  bit [2:0] result, captured;
  bit hit;
  always_comb begin
    if (!en) item = tagged None;
    else if (d[3]) item = tagged Pair '{d[3], d[2:0]};
    else item = tagged Short d[1:0];
    hit = item matches tagged Pair '{flag: 1'b1, data: .*} ? 1'b1 : 1'b0;
    case (item) matches
      tagged Short .x &&& (x != 0): result = {1'b1,x};
      tagged Pair '{.*, .x}: result = x;
      tagged None: result = 3'd7;
      default: result = 0;
    endcase
    if (item matches tagged Pair .p &&& p.flag) begin
      item = tagged None;
      captured = p.data;
    end else captured = 0;
  end
  tag_ok: assert property (@(posedge clk) hit == (en && d[3]));
  value_ok: assert property (@(posedge clk)
    result == (!en ? 3'd7 : d[3] ? d[2:0] : d[1:0] == 0 ? 3'd0 : {1'b1,d[1:0]}));
  snapshot: assert property (@(posedge clk) captured == (hit ? d[2:0] : 3'd0));
  wrong: assert property (@(posedge clk) hit == en);
endmodule
