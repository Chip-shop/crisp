module main #(parameter Kind = "Event", parameter string Name = "Status");
  initial begin
    $display("%s: %s", Name, Kind);
    packed_kind: assert (Kind inside {"Event", "Status"})
      else $error("bad %s", Kind);
    typed_name: assert (Name inside {"Event", "Status"});
    wrong: assert (Kind == "Status") else $display("expected Status");
  end
endmodule
