module main(input bit clk, input logic [3:0] v, input bit [3:0] w,
            input bit signed [3:0] s, input bit [68:0] wide);
  wire hit = v inside {4'd1, [4'd3:4'd5], 4'b1??0};
  wire masked = v ==? 4'b1xz0;
  wire between = v inside {[w:4'd8]};
  wire signed_hit = s inside {[-3:1]};
  set_match: assert property (@(posedge clk)
    hit == (v == 1 || (v >= 3 && v <= 5) || (v[3] && !v[0])));
  pattern: assert property (@(posedge clk) masked == (v[3] && !v[0]));
  negate: assert property (@(posedge clk) (v !=? 4'b1??0) == !masked);
  interval: assert property (@(posedge clk) between == (v >= w && v <= 8));
  signed_range: assert property (@(posedge clk) signed_hit == (s >= -3 && s <= 1));
  all_bits: assert property (@(posedge clk) v ==? 'z);
  high_bit: assert property (@(posedge clk)
    (wide ==? {1'b1, 68'bx}) == wide[68]);
  dynamic: assert property (@(posedge clk) (v inside {w}) == (v == w));
  bad_set: assert property (@(posedge clk) !hit);
  bad_mask: assert property (@(posedge clk) masked == v[3]);
endmodule
