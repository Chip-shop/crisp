#include <util/bitvector_types.h>
#include <util/cmdline.h>
#include <util/format_expr.h>
#include <util/message.h>
#include <util/tempfile.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/format_hooks.h>
#include <ebmc/resident_session.h>
#include <ebmc/transition_system.h>
#include <langapi/mode.h>
#include <slang-to-ebmc/slang_frontend.h>
#include <testing-utils/use_catch.h>
#include <verilog/verilog_expr.h>
#include <verilog/verilog_frontend_attrs.h>
#include <verilog/verilog_language.h>
#include <verilog/verilog_types.h>

#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <sstream>
#include <string>
#include <vector>

// The test program has no main() of its own that registers the front end.
[[maybe_unused]] static const bool registered =
  (slang_register_frontend(), true);

// The bounded controls of the first-pass expansion budget (check_sequence),
// shared by the first-pass test and the retry drift guard: the written
// sequence, whether it is accepted, and the reason it is not.
struct bounded_controlt
{
  const char *text;
  bool accepted;
  const char *reason;
  // A documented retry-only over-rejection (safe side): the retry screen
  // cannot evaluate a parameter, so it fails closed where the first pass
  // accepts.
  bool retry_only_rejects = false;
  // When non-null, overrides `reason` on the first-pass path (where
  // temporal_hazard screens nesting depth > 4096 before check_sequence).
  const char *first_pass_reason = nullptr;
};
static const bounded_controlt bounded_controls[] = {
  {"a[*4096]", true, ""},
  {"a[*4097]", false, "repetition expansion exceeds 4096 terms"},
  {"a[*1:90]", true, ""},
  {"a[*1:91]", false, "repetition expansion exceeds 4096 terms"},
  {"(a[*64])[*64]", true, ""},
  {"(a[*64])[*65]",
   false,
   "repetition expansion exceeds 4096 terms",
   false,
   "temporal nesting deeper than 4096 cycles"},
  {"(a or b)[*12]", true, ""},
  {"(a or b)[*13]", false, "repetition expansion exceeds 4096 terms"},
  {"(a or b)[*7] ##1 (a or b)[*6]", false, "repetition expansion exceeds 4096 terms"},
  {"(a within (b ##2 c))[*7]", true, ""},
  {"(a within (b ##2 c))[*8]", false, "repetition expansion exceeds 4096 terms"},
  {"a within (b ##4095 c)", true, ""},
  {"a within (b ##4096 c)", false, "repetition expansion exceeds 4096 terms"},
  {"a ##1 (a[*0:1])[*2]", false, "repeated sequence with empty match"},
  {"a[->4097]", false, "repetition expansion exceeds 4096 terms"},
  {"a[=4097]", false, "repetition expansion exceeds 4096 terms"},
  // the 4097 side of the boundary, a Boolean guard, and delay cardinality
  {"a[*4096] ##1 b", false, "repetition expansion exceeds 4096 terms"},
  {"(a[*64])[*64] ##1 b", false, "repetition expansion exceeds 4096 terms"},
  {"b throughout a[*4096]", true, ""},
  {"a ##[4095:4096] b", true, ""},
  // the first pass rejects every unbounded delay; for ##[+] b[*1:$] it
  // stops at the star, which the retry admits, before the delay
  {"a ##[+] (b ##[+] c)", false, "unbounded or invalid sequence delay"},
  {"a ##[+] b ##[+] c", false, "unbounded or invalid sequence delay"},
  {"a ##[+] b[*1:$]", false, "unbounded or invalid"},
  {"a ##[N:$] b", false, "unbounded or invalid sequence delay"},
  {"a ##[5000:$] b",
   false,
   "unbounded or invalid sequence delay",
   false,
   "temporal nesting deeper than 4096 cycles"},
  // within over a parameter delay: the retry saturates the unknown span
  {"b within (a ##N c)", true, "", true}};

TEST_CASE("Diagnostic limits cannot hide a generate error", "[ebmc][verilog]")
{
  temporary_filet fixture{"generate-errors", ".sv"};
  const auto path = fixture();
  // Slang reports 20 errors and stops visiting after 64. Exercise both
  // boundaries in isolation so even an incorrect fallback cannot start
  // native expansion of the loops.
  const unsigned count = GENERATE(21u, 70u);
  CAPTURE(count);
  std::ofstream source(path);
  source << "module main;\n";
  for(unsigned i = 0; i < count; ++i)
    source << "for(genvar k=0; k<131073; ++k) begin : g" << i << " end\n";
  source << "wire q = undeclared_name; endmodule\n";
  source.close();
  for(const auto *frontend : {"slang", "slang-strict"})
  {
    CAPTURE(frontend);
    const char *argv[] = {"ebmc", "--frontend", frontend, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    null_message_handlert messages;
    try
    {
      slang_elaborate(cmdline, messages);
      FAIL("An incomplete scan or a second error must stop elaboration");
    }
    catch(const ebmc_errort &error)
    {
      CHECK(error.exit_code() == 2);
      CHECK(error.what().find("maximum step limit") != std::string::npos);
      const bool incomplete =
        error.what().find("incomplete diagnostic collection") !=
        std::string::npos;
      CHECK(incomplete == (count == 70));
    }
  }
}

TEST_CASE(
  "A failed default only affects dependent properties",
  "[ebmc][verilog]")
{
  const bool late = GENERATE(false, true);
  temporary_filet fixture{"disable", ".sv"};
  const auto path = fixture();
  const std::string declaration = "default disable iff (rst);\n";
  std::ofstream(path) << R"(
module main(input wire clk, d);
  bit rst = 1;
  always @(posedge clk) rst = 0;
)" << (late ? "" : declaration)
                      << R"(
  guard: assume property (@(posedge clk) d);
  restrict property (@(posedge clk) d);
  dependent: assert property (@(posedge clk) !rst);
  independent: assert property (@(posedge clk) disable iff (1'b0) d || !d);
  always @(posedge clk) begin : checks
    now: assert(d || !d);
  end
)" << (late ? declaration : "")
                      << "endmodule\n";

  // A blocking writer is outside the verified NBA fragment.
  // Inspect both decisions without synthesizing this design.
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(late, mode);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    std::ostringstream output;
    stream_message_handlert messages{output};
    if(cmdline.get_value("frontend") == "slang-strict")
    {
      try
      {
        slang_elaborate(cmdline, messages);
        FAIL("strict accepted a state-dependent disable");
      }
      catch(const ebmc_errort &error)
      {
        CHECK(error.exit_code() == 2);
        CHECK(
          error.what().find("state-dependent disable iff") !=
          std::string::npos);
      }
      continue;
    }
    const auto model = slang_elaborate(cmdline, messages);
    REQUIRE(model.has_value());
    CHECK(messages.get_message_count(messaget::M_WARNING) == 3);
    for(std::string name :
        {"guard", ".1", "dependent", "independent", "checks.now"})
    {
      CAPTURE(name);
      const auto &symbols = model->symbol_table.symbols;
      const auto it = symbols.find("Verilog::$root.main." + name);
      REQUIRE(it != symbols.end());
      const auto &type = it->second.type;
      const bool assumption = name == "guard" || name == ".1";
      CHECK(type.get_bool("#slang_assumption") == assumption);
      CHECK(
        type.get("#slang_unsupported") == (assumption || name == "dependent"
                                             ? "state-dependent disable iff"
                                             : ""));
    }
    for(const auto &item :
        model->symbol_table.lookup_ref("Verilog::main").value.operands())
      CHECK(item.id() != ID_verilog_default_disable);
  }
}

TEST_CASE("Unsupported timing stays local to the property", "[ebmc][verilog]")
{
  // A parallel antecedent can lose pending endpoints after a match.
  // Keep this unsupported case local to the affected property.
  const std::string item = GENERATE(
    "p: assert property",
    "p: assume property",
    "restrict property",
    "p: cover property");
  const std::string op = GENERATE("#-#", "#=#");
  const bool cover = item == "p: cover property";
  const bool restrict_item = item == "restrict property";
  const std::string body =
    cover ? "a ##1 b" : "a |-> ((a ##[1:2] b and a) " + op + " d)";
  temporary_filet file{"timing-gap", ".sv"};
  const auto path = file();
  const bool dual_first = cover && op == "#=#";
  const std::string dual =
    "dual: assert property (@(posedge clk) not strong(a ##1 b));\n";
  const auto check = item + " (@(posedge clk) " + body + ");\n";
  std::ofstream(path)
    << "module main(input wire clk, a, b, d);\n"
    << (dual_first ? dual + check : check + dual)
    << "keep: assert property (@(posedge clk) a || !a);\nendmodule\n";
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(item, op, mode);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    null_message_handlert messages;
    const std::string reason = cover ? "property CoverProperty" : "followed-by";
    if(cmdline.get_value("frontend") == "slang-strict")
    {
      try
      {
        slang_elaborate(cmdline, messages);
        FAIL("strict accepted unsupported timing");
      }
      catch(const ebmc_errort &error)
      {
        CHECK(error.exit_code() == 2);
        CHECK(
          error.what().find(dual_first ? "property Assert" : reason) !=
          std::string::npos);
      }
      continue;
    }
    const auto model = slang_elaborate(cmdline, messages);
    REQUIRE(model.has_value());
    const auto &symbols = model->symbol_table;
    const auto &p = symbols.lookup_ref(
      restrict_item ? "Verilog::$root.main..1" : "Verilog::$root.main.p");
    CHECK(p.type.get("#slang_unsupported") == reason);
    CHECK(
      p.type.get_bool("#slang_assumption") ==
      (restrict_item || item == "p: assume property"));
    CHECK(
      symbols.lookup_ref("Verilog::$root.main.dual")
        .type.get("#slang_unsupported") == "property Assert");
    CHECK(symbols.lookup_ref("Verilog::$root.main.keep")
            .type.get("#slang_unsupported")
            .empty());
  }
}

TEST_CASE(
  "Temporal hazards stay local or block a native retry",
  "[ebmc][verilog]")
{
  // These are frontend-only checks. Never run a native evaluator on them.
  const std::string text = GENERATE(
    "nexttime[1+2] a",
    "s_nexttime[4097] b",
    "always[0:19] always[0:19] a",
    "always[0:89] (case (a) b: d; endcase)",
    "always[0:1] strong(a[*3000])",
    "not (a ##1 b |-> d)",
    "(a ##1 b |-> d) implies a",
    "b iff (a ##1 b |-> d)",
    "not (if(a) a ##1 b |=> d else b)",
    "accept_on (stop) (if (a) nexttime b else nexttime[4] d)",
    "sync_accept_on (stop) eventually[1:2] b",
    "reject_on (stop) ((nexttime a) implies nexttime[4] b)",
    "sync_reject_on (stop) (a ##[1:3] b)",
    "disable iff (stop) (if(a) nexttime b else nexttime[4] d)",
    "accept_on (stop) nexttime[1+2] a",
    "(a[*0:1] ##1 b[*0:1]) ##[1:2] d |-> a",
    "nullable ##[1:2] d |-> a",
    "inherited",
    "named",
    "cover");
  const bool inherited = text == "inherited";
  const bool cover = text == "cover";
  const bool named = text == "named";
  const std::string body = inherited ? "if(a) nexttime b else nexttime[4] d"
                           : named   ? "accept_on (stop) delayed"
                           : cover   ? "a ##1 b |-> d"
                                     : text;
  // On a retry, native decides abort exactness: the abort-only rows and the
  // single-clock cost-guard rows request a retry; the unsafe hazards still
  // block it.
  const bool e16 = text.find("##[1:2] d") != std::string::npos;
  const bool abort_only =
    !e16 && text.find("[1+2]") == std::string::npos &&
    (text.find("_on") != std::string::npos ||
     text.find("disable iff") == 0 || inherited || named);
  const bool cost_only = text.find("always[") == 0;
  const bool allows_retry = abort_only || cost_only;
  const std::string reason =
    text.find("[1+2]") != std::string::npos || text == "s_nexttime[4097] b"
      ? "unsafe temporal bound"
    : e16 ? "empty sequence in ranged delay"
    : text.find("always[") == 0 ? "temporal expansion"
    : text.find("disable iff") == 0 || inherited
      ? "variable completion under disable iff"
    : body.find("_on") != std::string::npos
      ? "variable completion under assertion abort"
      : "negated timed implication";
  for(const auto *mode : {"slang-strict", "slang", "retry"})
  {
    const std::string test = mode;
    const bool retry = test == "retry";
    temporary_filet file{"temporal-guard", ".sv"};
    const auto path = file();
    std::ofstream source(path);
    // A compilation-unit checker forces the whole-design retry. Retarget
    // these tests once such checkers are lowered.
    if(retry)
      source << "checker unused_chk; endchecker\n";
    source << "module main(input bit clk, a, b, d, stop);\n";
    if(inherited)
      source << "default disable iff (stop);\n";
    if(named)
      source << "property delayed; if(a) nexttime b else nexttime[4] d; "
                "endproperty\n";
    if(text.find("nullable") == 0)
      source << "sequence nullable; a[*0:1] ##1 b[*0:1]; endsequence\n";
    source << "guard: " << (cover ? "cover" : "assume")
           << " property (@(posedge clk) " << body << ");\n"
           << "keep: assert property (@(posedge clk) a || !a); endmodule\n";
    source.close();
    const char *argv[] = {
      "ebmc", "--frontend", retry ? "slang" : mode, path.c_str()};
    cmdlinet cmdline;
    CAPTURE(text, mode);
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    std::ostringstream output;
    stream_message_handlert messages{output};
    try
    {
      auto model = slang_elaborate(cmdline, messages);
      if(retry)
      {
        REQUIRE(allows_retry);
        CHECK_FALSE(model.has_value());
        if(cost_only)
        {
          CHECK(output.str().find(reason) != std::string::npos);
          CHECK(
            output.str().find("on retry; native decides") != std::string::npos);
          CHECK(
            output.str().find("using --frontend ebmc") != std::string::npos);
        }
        else
          CHECK(
            output.str().find("on retry; native decides") == std::string::npos);
        continue;
      }
      REQUIRE(test == "slang");
      REQUIRE(model.has_value());
      const auto &symbols = model->symbol_table;
      const auto &guard = symbols.lookup_ref("Verilog::$root.main.guard").type;
      CHECK(guard.get_bool("#slang_assumption") == !cover);
      CHECK(
        id2string(guard.get("#slang_unsupported"))
          .find(cover ? "property CoverProperty" : reason) !=
        std::string::npos);
      CHECK(symbols.lookup_ref("Verilog::$root.main.keep")
              .type.get("#slang_unsupported")
              .empty());
    }
    catch(const ebmc_errort &error)
    {
      CAPTURE(error.what());
      REQUIRE(test != "slang");
      REQUIRE_FALSE((retry && allows_retry));
      CHECK(error.exit_code() == 2);
      CHECK(
        error.what().find(
          named && !retry   ? "named assertion body"
          : cover && !retry ? "property CoverProperty"
                            : reason) != std::string::npos);
    }
  }
}

TEST_CASE(
  "Parenthesized names and shorthand delays are screened on retry",
  "[ebmc][verilog]")
{
  // These are frontend-only checks. Never run a native evaluator on them.
  // Slang keeps the inner name's range on the instance of a parenthesized
  // name, and stores ##[+] and ##[*] without a range selector.
  // Expected: "" = a safe retry; otherwise the exit 2 reason.
  const char *empty = "empty sequence in ranged delay";
  const auto [body, reason] = GENERATE_COPY(table<std::string, std::string>({
    {"nullable ##[1:2] d |-> a", empty},
    {"(nullable) ##[1:2] d |-> a", empty},
    {"((nullable)) ##[1:2] d |-> a", empty},
    {"hazard", empty},
    {"(hazard)", empty},
    {"1[*0] ##[+] b |-> d", empty},
    {"a ##[+] b[*0:1] |-> d", empty},
    {"1[*0] ##[*] b |-> d", empty},
    {"a ##[*] b[*0:1] |-> d", empty},
    {"nullable ##[+] d |-> a", empty},
    {"a ##[+] b |-> d", "unbounded or invalid sequence delay"},
    {"a ##[*] b |-> d", "unbounded or invalid sequence delay"},
    // unbounded Boolean stars count once: they stay admitted
    {"star_named", ""},
    {"disable iff (stop) a ##1 (b)[*0:$] ##1 d |-> a", ""},
    {"a ##1 b[*1:$] ##1 d |-> a", ""},
    {"a ##1 b[*0:$] ##1 d ##1 (a)[*1:$] ##1 b |-> d", ""},
    // a fixed delay only adds span, up to the 4096-cycle nesting cutoff
    {"a |-> ##D b", ""},
    {"a |-> ##(D + 1) b", ""},
    {"a |-> ##(2) b", ""},
    {"a ##4096 b |-> d", ""},
    {"a ##4097 b |-> d", "temporal nesting deeper than 4096 cycles on retry"}}));
  temporary_filet file{"retry-screen", ".sv"};
  const auto path = file();
  std::ofstream(path)
    << "checker unused_chk; endchecker "
       "module main(input bit clk, a, b, d, stop);\n"
    << "localparam integer D = 2;\n"
    << "sequence nullable; a[*0:1] ##1 b[*0:1]; endsequence\n"
    << "property hazard; (a[*0:1] ##1 b[*0:1]) ##[1:2] d |-> a; endproperty\n"
    << "property star_named; disable iff (stop) a ##1 (b)[*0:$] ##1 d |-> a; "
       "endproperty\n"
    << "guard: assert property (@(posedge clk) " << body << "); endmodule\n";
  const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
  cmdlinet cmdline;
  CAPTURE(body);
  REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
  null_message_handlert messages;
  try
  {
    const auto model = slang_elaborate(cmdline, messages);
    REQUIRE(reason.empty());
    CHECK_FALSE(model.has_value());
  }
  catch(const ebmc_errort &error)
  {
    CAPTURE(error.what());
    REQUIRE_FALSE(reason.empty());
    CHECK(error.exit_code() == 2);
    CHECK(error.what().find(reason) != std::string::npos);
  }
}

TEST_CASE(
  "An unclocked property falls back only through the retry screen",
  "[ebmc][verilog]")
{
  // These are frontend-only checks. Never run a native evaluator on them.
  // Expected: "" = a whole-design fallback; otherwise the exit 2 reason.
  const auto [guard, reason] = GENERATE(table<std::string, std::string>(
    {{"a |-> ##1 b", ""},
     {"a ##[+] b |-> d", "unbounded or invalid sequence delay"},
     {"a[*0:1] ##[1:2] d |-> b", "empty sequence in ranged delay"}}));
  temporary_filet file{"unclocked", ".sv"};
  const auto path = file();
  std::ofstream(path)
    << "module main(input bit clk, a, b, d);\n"
    << "reg q = 0; always @(posedge clk) q <= a;\n"
    << "property follows; q |=> a; endproperty\n"
    << "p: assert property (follows);\n"
    << "guard: assert property (@(posedge clk) " << guard << "); endmodule\n";
  const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
  cmdlinet cmdline;
  CAPTURE(guard);
  REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
  null_message_handlert messages;
  try
  {
    const auto model = slang_elaborate(cmdline, messages);
    REQUIRE(reason.empty());
    CHECK_FALSE(model.has_value());
  }
  catch(const ebmc_errort &error)
  {
    CAPTURE(error.what());
    REQUIRE_FALSE(reason.empty());
    CHECK(error.exit_code() == 2);
    CHECK(error.what().find(reason) != std::string::npos);
  }
}

TEST_CASE(
  "Drift guard: retry and first pass share the expansion budget",
  "[ebmc][verilog]")
{
  // These are frontend-only checks. Never run a native evaluator on them.
  // The bounded controls of the first-pass budget, in forms a retry now
  // admits: under accept_on (bound, inactive and incomplete paths) and as a
  // named sequence under disable iff (bound path). The first pass
  // (check_sequence) and the retry screen (sequence_hazard) must give the
  // same verdict and reason on every control.
  const auto control = GENERATE(
    from_range(std::begin(bounded_controls), std::end(bounded_controls)));
  const std::string text = control.text;
  // unclocked: a default clocking block, no clocking event in the property;
  // disabled: a clocking event and disable iff around the implication.
  for(const std::string where :
      {"first-pass",
       "bound",
       "named",
       "inactive",
       "incomplete",
       "unclocked",
       "disabled"})
  {
    temporary_filet file{"retry-budget", ".sv"};
    const auto path = file();
    std::ofstream src(path);
    const bool incomplete = where == "incomplete";
    const bool unseen = incomplete || where == "inactive";
    const bool first_pass = where == "first-pass";
    const bool retry_rejects = control.retry_only_rejects && !first_pass;
    const bool accepted = control.accepted && !retry_rejects;
    const std::string reason =
      retry_rejects ? "repetition expansion exceeds 4096 terms"
      : first_pass && control.first_pass_reason ? control.first_pass_reason
                                                : control.reason;
    if(!incomplete && !first_pass)
      src << "checker unused_chk; endchecker\n";
    src << "module main(input bit clk, a, b, c, d, stop);\n";
    if(incomplete)
      src << "for(genvar i=0;i<131073;++i) begin : g if(i==131072) begin : "
             "last\nleaf u(clk,a,b,c,d,stop); end end\nendmodule\n"
          << "module leaf(input bit clk, a, b, c, d, stop);\n";
    else if(unseen)
      src << "if(0) begin : inactive leaf u(clk,a,b,c,d,stop); end\n"
          << "endmodule\nmodule leaf(input bit clk, a, b, c, d, stop);\n";
    src << "localparam int N = 2;\n";
    if(where == "named")
      src << "sequence big; " << text << "; endsequence\n"
          << "p: assert property (@(posedge clk) disable iff (stop) big |-> d);\n";
    else if(where == "unclocked")
      src << "default clocking cb @(posedge clk); endclocking\n"
          << "p: assert property (accept_on(stop) ((" << text << ") |-> d));\n";
    else if(where == "disabled")
      src << "p: assert property (@(posedge clk) disable iff (stop) (" << text
          << ") |-> d);\n";
    else
      src << "p: assert property (@(posedge clk) accept_on(stop) ((" << text
          << ") |-> d));\n";
    src << "endmodule\n";
    src.close();
    const char *argv[] = {
      "ebmc",
      "--top",
      "main",
      "--frontend",
      first_pass ? "slang-strict" : "slang",
      path.c_str()};
    cmdlinet cmdline;
    CAPTURE(text, where);
    REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
    null_message_handlert messages;
    // CHECK, not REQUIRE: every path reports its own outcome.
    try
    {
      const auto model = slang_elaborate(cmdline, messages);
      CHECK(accepted);
      // The first pass keeps its model; a retry hands the design to native.
      CHECK(model.has_value() == first_pass);
    }
    catch(const ebmc_errort &error)
    {
      CAPTURE(error.what());
      CHECK_FALSE(accepted);
      CHECK(error.exit_code() == 2);
      CHECK(error.what().find(reason) != std::string::npos);
    }
  }
}

TEST_CASE(
  "Initialized property locals cost one capture term on every path",
  "[ebmc][verilog]")
{
  // These are frontend-only checks. Never run a native evaluator on them.
  // An initialized property local adds a capture antecedent (one term) to
  // the instance on the first pass; the retry screen must count it too.
  const auto count = GENERATE(4095, 4096);
  const bool init = GENERATE(true, false);
  for(const std::string where :
      {"first-pass", "bound", "inactive", "incomplete"})
  {
    temporary_filet file{"retry-capture", ".sv"};
    const auto path = file();
    std::ofstream src(path);
    const bool incomplete = where == "incomplete";
    const bool unseen = incomplete || where == "inactive";
    const bool first_pass = where == "first-pass";
    if(!incomplete && !first_pass)
      src << "checker unused_chk; endchecker\n";
    src << "module main(input bit clk, a, d);\n";
    if(incomplete)
      src << "for(genvar i=0;i<131073;++i) begin : g if(i==131072) begin : "
             "last\nleaf u(clk,a,d); end end\nendmodule\n"
          << "module leaf(input bit clk, a, d);\n";
    else if(unseen)
      src << "if(0) begin : inactive leaf u(clk,a,d); end\n"
          << "endmodule\nmodule leaf(input bit clk, a, d);\n";
    src << (init ? "property p; bit v = d; v; endproperty\n"
                 : "property p; d; endproperty\n")
        << "q: assert property (@(posedge clk) a[*" << count << "] |-> p);\n"
        << "endmodule\n";
    src.close();
    // Unseen named properties are rejected on retry independently of the
    // budget; elsewhere only the initialized 4096 case exceeds it.
    const bool accepted = !unseen && !(init && count == 4096);
    const std::string reason =
      incomplete ? "named assertion in incomplete hierarchy"
      : unseen   ? "unverified temporal property on retry"
                 : "repetition expansion exceeds 4096 terms";
    const char *argv[] = {
      "ebmc",
      "--top",
      "main",
      "--frontend",
      first_pass ? "slang-strict" : "slang",
      path.c_str()};
    cmdlinet cmdline;
    const std::string shape =
      std::string(init ? "init " : "plain ") + std::to_string(count);
    CAPTURE(shape, where);
    REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
    null_message_handlert messages;
    try
    {
      const auto model = slang_elaborate(cmdline, messages);
      CHECK(accepted);
      CHECK(model.has_value() == first_pass);
    }
    catch(const ebmc_errort &error)
    {
      CAPTURE(error.what());
      CHECK_FALSE(accepted);
      CHECK(error.exit_code() == 2);
      CHECK(error.what().find(reason) != std::string::npos);
    }
  }
}

TEST_CASE(
  "Multi-module temporal properties need one recorded clock",
  "[ebmc][verilog]")
{
  // These are frontend-only checks. Never run a native evaluator on them:
  // native drops the second clock.
  const auto [body, gap] = GENERATE(table<std::string, std::string>(
    {{"p: assert property (@(posedge clk) a |=> @(posedge clk2) b);",
      "slang frontend: property Assert not supported"},
     {"p: assert property (@(posedge clk) a |=> $rose(b, @(posedge clk2)));",
      "slang frontend: property Assert not supported"},
     {"property pa; @(posedge clk) a |=> b; endproperty\n"
      "property pb; @(posedge clk2) a |=> b; endproperty\n"
      "env: assume property (pb);\np: assert property (pa);",
      "slang frontend: unverified named assertion clock not supported"}}));
  temporary_filet file{"multi-clock", ".sv"};
  const auto path = file();
  std::ofstream(path)
    << "module child(input bit clk, clk2, a, b);\n"
    << body << "\nendmodule\n"
    << "module main(input bit clk, clk2, a, b);\n"
    << "child c(.clk(clk), .clk2(clk2), .a(a), .b(b));\nendmodule\n";
  CAPTURE(body);
  const char *argv[] = {
    "ebmc", "--top", "main", "--frontend", "slang-strict", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):(slang-clock-mode):"));
  cmdline.set("slang-clock-mode", "single");
  null_message_handlert messages;
  try
  {
    (void)slang_elaborate(cmdline, messages);
    FAIL("a second clock must keep the property a gap");
  }
  catch(const ebmc_errort &error)
  {
    WARN(error.what());
    CHECK(error.exit_code() == 2);
    CHECK(error.what().find(gap) != std::string::npos);
  }
}

TEST_CASE(
  "Four-state intermediate values stay off the multi-module route",
  "[ebmc][verilog]")
{
  // Frontend-only: slang types /, %, and ** as four-state even on bit
  // operands, so they must stay off the widened route whose two-valued
  // lowering would hide X.
  const std::string text = GENERATE(
    "(x / y) == (x / y)", "(x % y) == (x % y)", "(x ** y) == (x ** y)");
  temporary_filet file{"four-state-intermediate", ".sv"};
  const auto path = file();
  std::ofstream(path)
    << "module child(input bit clk, input bit [3:0] x, y);\n"
    << "p: assert property (@(posedge clk) 1'b1 |=> " << text << ");\n"
    << "endmodule\nmodule main(input bit clk, input bit [3:0] x, y);\n"
    << "child c(.clk(clk), .x(x), .y(y));\nendmodule\n";
  CAPTURE(text);
  const char *argv[] = {
    "ebmc", "--top", "main", "--frontend", "slang-strict", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
  null_message_handlert messages;
  try
  {
    (void)slang_elaborate(cmdline, messages);
    FAIL("a four-state intermediate must keep the property a gap");
  }
  catch(const ebmc_errort &error)
  {
    WARN(error.what());
    CHECK(error.exit_code() == 2);
    CHECK(
      error.what().find("slang frontend: property Assert not supported") !=
      std::string::npos);
  }
}

TEST_CASE(
  "Hierarchical operands stay off the multi-module route",
  "[ebmc][verilog]")
{
  // Frontend-only: a hierarchical read must not reach the widened rule (no
  // native verdict is taken). A two-state child signal is stopped by the
  // hierarchical rejection alone; a four-state one also by the type veto.
  const std::string signal = GENERATE("logic s", "bit t");
  const std::string name = signal.substr(signal.size() - 1);
  temporary_filet file{"hierarchical-read", ".sv"};
  const auto path = file();
  std::ofstream(path)
    << "module child; " << signal << "; endmodule\n"
    << "module main(input bit clk); child c();\n"
    << "p: assert property (@(posedge clk) 1'b1 |=> c." << name << " == c."
    << name << ");\nendmodule\n";
  CAPTURE(signal);
  const char *argv[] = {
    "ebmc", "--top", "main", "--frontend", "slang-strict", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
  null_message_handlert messages;
  try
  {
    (void)slang_elaborate(cmdline, messages);
    FAIL("a hierarchical 4-state read must keep the property a gap");
  }
  catch(const ebmc_errort &error)
  {
    WARN(error.what());
    CHECK(error.exit_code() == 2);
    CHECK(
      error.what().find("slang frontend: property Assert not supported") !=
      std::string::npos);
  }
}

TEST_CASE(
  "A named cross-instance property rejects state-dependent disable iff",
  "[ebmc][verilog]")
{
  temporary_filet file{"named-disable", ".sv"};
  const auto path = file();
  std::ofstream(path)
    << "module child(input bit clk, a, output bit q);\n"
    << "always_ff @(posedge clk) q <= a;\nendmodule\n"
    << "module main(input bit clk, r, a, b); bit q;\n"
    << "child c(.clk(clk), .a(a), .q(q));\n"
    << "property p; @(posedge clk) disable iff (q) a |=> b; endproperty\n"
    << "assert property (p);\nendmodule\n";
  const char *argv[] = {
    "ebmc", "--top", "main", "--frontend", "slang-strict", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
  null_message_handlert messages;
  try
  {
    (void)slang_elaborate(cmdline, messages);
    FAIL("expected a state-dependent disable diagnostic");
  }
  catch(const ebmc_errort &error)
  {
    WARN(error.what());
    CHECK(error.exit_code() == 2);
    CHECK(
      error.what().find(
        "slang frontend: state-dependent disable iff not supported") !=
      std::string::npos);
  }
}

// A design whose clocks are not proven to be one is never sent to native.
static void require_clock_error(const cmdlinet &cmdline, const char *reason)
{
  null_message_handlert messages;
  try
  {
    slang_elaborate(cmdline, messages);
    FAIL("relaxed mode accepted an unproven clock");
  }
  catch(const ebmc_errort &error)
  {
    CHECK(error.exit_code() == 2);
    CHECK(error.what().find(reason) != std::string::npos);
  }
}

TEST_CASE(
  "A second clock in the inventory keeps an eligible property a gap",
  "[ebmc][verilog]")
{
  // Frontend-only. p alone would take the multi-module rule. A second clock
  // reached only through a used named body or a nested event must still keep
  // p a gap, so the first error stays on p's line (2).
  const std::string other = GENERATE(
    "property pb; @(posedge clk2) a |=> b; endproperty\n"
    "env: assume property (pb);",
    "q: assert property (@(posedge clk) a |=> @(posedge clk2) b);");
  temporary_filet file{"clock-inventory", ".sv"};
  const auto path = file();
  std::ofstream(path)
    << "module child(input bit clk, clk2, a, b);\n"
    << "p: assert property (@(posedge clk) a |=> b);\n"
    << other << "\nendmodule\n"
    << "module main(input bit clk, clk2, a, b);\n"
    << "child c(.clk(clk), .clk2(clk2), .a(a), .b(b));\nendmodule\n";
  CAPTURE(other);
  const char *argv[] = {
    "ebmc", "--top", "main", "--frontend", "slang-strict", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):(slang-clock-mode):"));
  cmdline.set("slang-clock-mode", "single");
  null_message_handlert messages;
  try
  {
    (void)slang_elaborate(cmdline, messages);
    FAIL("the second clock must keep p a gap");
  }
  catch(const ebmc_errort &error)
  {
    const auto line = error.location().get_line();
    WARN("line " << line << ": " << error.what());
    CHECK(error.exit_code() == 2);
    CHECK(line == "2");
  }
  // Relaxed: neither the cycle model nor native tells the clocks apart.
  const char *relaxed[] = {
    "ebmc", "--top", "main", "--frontend", "slang", path.c_str()};
  cmdlinet relaxed_cmdline;
  REQUIRE_FALSE(
    relaxed_cmdline.parse(6, relaxed, "(top):(frontend):(slang-clock-mode):"));
  relaxed_cmdline.set("slang-clock-mode", "single");
  require_clock_error(relaxed_cmdline, "non-single-clock posedge");
}

TEST_CASE("Unrelated properties do not prevent safe retries", "[ebmc][verilog]")
{
  const std::string text = GENERATE(
    "accept_on (stop) a); assert property (@(posedge clk) if(a) b else d",
    "not d); assert property (@(posedge clk) a ##1 b |-> d",
    "not (not (a ##1 b |-> d))",
    "not ((a ##1 b |-> d) implies a)");
  temporary_filet file{"separate-properties", ".sv"};
  const auto path = file();
  std::ofstream(path)
    << "checker unused_chk; endchecker "
       "module main(input bit clk, a,b,d,stop);\n"
    << "assert property (@(posedge clk) " << text << "); endmodule\n";
  CAPTURE(text);
  const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
  std::ostringstream output;
  stream_message_handlert messages{output};
  CHECK_FALSE(slang_elaborate(cmdline, messages).has_value());
  CHECK(
    output.str().find("unused compilation-unit checker") !=
    std::string::npos);
}

TEST_CASE("Property cases retain sequence guards", "[ebmc][verilog]")
{
  const std::string test = GENERATE(
    "case (a) b: b[*4097]; default: d; endcase",
    "case (a) b: b; default: d[*4097]; endcase",
    "case (a) b: b[*3000]; default: d[*3000]; endcase",
    "case (a) b: b; default: d[*0:1] ##[1:2] b; endcase",
    "d |-> (not strong(a ##1 b))");
  temporary_filet file{"case-limits", ".sv"};
  const auto path = file();
  std::ofstream(path) << "module main(input bit clk,a,b,d);\n"
                      << "restrict property (@(posedge clk) " << test
                      << "); endmodule\n";
  const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
  CAPTURE(test);
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
  null_message_handlert messages;
  auto model = slang_elaborate(cmdline, messages);
  REQUIRE(model.has_value());
  const auto &guard =
    model->symbol_table.lookup_ref("Verilog::$root.main..1").type;
  CHECK(guard.get_bool("#slang_assumption"));
  CHECK(
    guard.get("#slang_unsupported") ==
    (test[0] == 'd' ? "nested assertion strength under negation"
     : test.find("##") != std::string::npos
       ? "empty sequence in ranged delay"
       : "repetition expansion exceeds 4096 terms"));
}

TEST_CASE(
  "Unelaborated assertions cannot expose an unsafe retry",
  "[ebmc][verilog]")
{
  // These are frontend-only checks. Never run a native evaluator on them.
  // Expected: "" = a safe retry; otherwise the exit 2 reason.
  const char *unverified = "unverified temporal property on retry";
  const auto [body, reason] = GENERATE_COPY(table<std::string, std::string>({
    {"a ##[1:2] b #-# d", unverified},
    {"a ##[1:2] b #=# d", unverified},
    {"always[0:4096] b", unverified},
    {"nexttime[4096] b", unverified},
    {"always[0:89] (nexttime b)", unverified},
    {"always[0:89] (case (a) b: d; endcase)", unverified},
    {"(always[0:64] b) iff a", unverified},
    {"accept_on(stop) nexttime[1+2] a", unverified},
    {"reject_on(stop) delayed()", unverified},
    {"sync_accept_on(stop) delayed", unverified},
    // native decides abort exactness itself
    {"accept_on(stop) a", ""},
    {"accept_on(stop) (a |-> ##[1:2] b)", ""},
    {"disable iff (stop) a ##1 b |-> d", ""},
    {"reject_on(stop) (a ##1 b |-> d)", ""},
    // unbounded stars with a minimum of 0 or 1 over a Boolean
    {"a ##1 b[*0:$] ##1 d |-> a", ""},
    {"b[*1:$] |-> d", ""},
    {"b[*] ##1 d |-> a", ""},
    // the native sequence rewriter's empty-match hazards (E16)
    {"(a[*0:1] ##1 b[*0:1]) ##[1:2] d |-> a", "empty sequence in ranged delay"},
    {"accept_on(stop) ((a[*0:1] ##1 b[*0:1]) ##[1:2] d |-> a)",
     "empty sequence in ranged delay"},
    {"a ##[1:2] b[*0:1] |-> d", "empty sequence in ranged delay"},
    {"b[*0:1] ##[1:1] d |-> a", "empty sequence in ranged delay"},
    {"a ##1 b[*0:1] ##[1:2] d |-> a", "empty sequence in ranged delay"},
    {"(b[*0:1])[*2] |-> d", "repeated sequence with empty match"},
    {"first_match(b[*0:1]) |-> d", "empty sequence in first_match"},
    {"b[*0:0] ##1 d |-> a", "invalid or all-empty repetition range"},
    {"a ##1 b[+] |-> d", "unbounded or invalid repetition"},
    {"b[+] |-> d", "unbounded or invalid repetition"},
    {"b[*2:$] |-> d", "unbounded or invalid repetition"},
    {"b[*N] |-> d", "nonliteral repetition count"},
    {"1[*0] ##[+] b |-> d", "empty sequence in ranged delay"},
    {"a ##[+] b[*0:1] |-> d", "empty sequence in ranged delay"},
    {"1[*0] ##[*] b |-> d", "empty sequence in ranged delay"},
    {"a ##[*] b[*0:1] |-> d", "empty sequence in ranged delay"},
    {"a ##[+] b |-> d", "unbounded or invalid sequence delay"},
    {"a ##[*] b |-> d", "unbounded or invalid sequence delay"},
    {"b[->1:2] |-> d", "nonconsecutive repetition count or operand"},
    {"b[=1:2] ##1 d |-> a", "nonconsecutive repetition count or operand"},
    {"b[->2] |-> d", ""},
    // Based literals (generated specs write 32'sb...): only lowercase 'b, 'sb,
    // 'd, 'sd with a written size of at least 32 and a value of at most
    // 2^31 - 2 are known constants. Literal counts:
    {"a[*32'sb0:$] ##32'sb1 b |-> d", ""},
    {"b[*32'b11] |-> d", ""},
    {"b[*32'sb1] |-> d", ""},
    {"b[*32'd2] |-> d", ""},
    {"b[*3_2'b1] |-> d", ""},
    {"b[*650'd1] |-> d", ""},
    {"b[*32'd5000] |-> d", "repetition expansion exceeds 4096 terms"},
    {"b[*31'd1] |-> d", "nonliteral repetition count"},
    {"b[*4'b11] |-> d", "nonliteral repetition count"},
    {"b[*2'bx1] |-> d", "nonliteral repetition count"},
    {"b[*4'sb1111] |-> d", "nonliteral repetition count"},
    {"a[*1'sb0:2] ##1 b |-> d", "nonliteral repetition count"},
    {"a[*1'sb0:$] ##1 b |-> d", "nonliteral repetition count"},
    {"b[*'sb1] |-> d", "nonliteral repetition count"},
    {"b[*'b1] |-> d", "nonliteral repetition count"},
    {"b[*'shF] |-> d", "nonliteral repetition count"},
    {"b[*'so7] |-> d", "nonliteral repetition count"},
    {"b[*32'He] |-> d", "nonliteral repetition count"},
    {"b[*32'hE] |-> d", "nonliteral repetition count"},
    {"b[*32'o7] |-> d", "nonliteral repetition count"},
    {"b[*32'B1] |-> d", "nonliteral repetition count"},
    {"b[*32'Sb1] |-> d", "nonliteral repetition count"},
    // ranged delays
    {"a ##[32'd1:32'd2] b |-> d", ""},
    {"a ##['sd2:3] b |-> d", "unbounded or invalid sequence delay"},
    {"a ##[4'd1:4'd2] b |-> d", "unbounded or invalid sequence delay"},
    // singleton delays (a parameter delay keeps the saturated span)
    {"a ##32'sb10 b |-> d", ""},
    {"a ##'sd2 b |-> d", "unbounded or invalid sequence delay"},
    {"a ##'sb1 b |-> d", "unbounded or invalid sequence delay"},
    {"a ##(4'd2) b |-> d", "unbounded or invalid sequence delay"},
    {"a ##32'sh7FFFFFFF b |-> d", "unbounded or invalid sequence delay"},
    // an unrepresentable range endpoint or literal singleton fails closed
    {"a ##[4294967296:4294971392] b |-> d", "unbounded or invalid sequence delay"},
    {"a ##4294967296 b |-> d", "unbounded or invalid sequence delay"},
    // every literal is capped at 2^31 - 2 (native types an unsized decimal
    // from 2^31 as negative); a literal outside the rule fails closed
    {"a ##2147483648 b |-> d", "unbounded or invalid sequence delay"},
    {"a ##2147483646 b |-> d", ""},
    {"a ##2147483647 b |-> d", "unbounded or invalid sequence delay"},
    {"b[*32'sd2] |-> d", ""},
    // every other literal singleton fails closed too (unbased, real)
    {"a ##'x b |-> d", "unbounded or invalid sequence delay"},
    {"a ##('z) b |-> d", "unbounded or invalid sequence delay"},
    {"a ##'1 b |-> d", "unbounded or invalid sequence delay"},
    {"a ##1.0 b |-> d", "unbounded or invalid sequence delay"},
    // slang's number parser rejects these before any hierarchy selection;
    // the screen's own zero-size and digit checks stay defensive
    {"b[*0'b0] |-> d", "size of vector literal cannot be zero"},
    {"b[*32'b_] |-> d", "numeric literals must not start with a leading underscore"},
    {"b[*65'd1] |-> d", ""},
    {"b[*128'd1] |-> d", ""}}));
  const bool named = body.find("delayed") != std::string::npos;
  for(bool truncated : {false, true})
  {
    if(named && truncated)
      continue; // Named declarations already stop incomplete generation.
    temporary_filet file{"unbound-temporal", ".sv"};
    const auto path = file();
    std::ofstream src(path);
    if(!truncated)
      src << "checker unused_chk; endchecker\n";
    src << "module main(input bit clk, a, b, d, stop);\n";
    if(truncated)
      src << "for(genvar i=0;i<131073;++i) begin : g if(i==131072) begin : "
             "last\n";
    else
      src << "if(0) begin : inactive\n";
    src << "leaf u(clk,a,b,d,stop); end\n"
        << (truncated ? "end\n" : "")
        << "endmodule\nmodule leaf(input bit clk, a, b, d, stop);\n"
        << "localparam int N = 2;\n";
    if(named)
      src << "property delayed; if(a) nexttime b else nexttime[4] d; "
             "endproperty\n";
    src << "assert property (@(posedge clk) " << body << ");\n";
    if(reason.empty())
      src << "assert property (@(posedge clk) if(a) b else d);\n";
    src << "endmodule\n";
    src.close();
    const char *argv[] = {
      "ebmc", "--top", "main", "--frontend", "slang", path.c_str()};
    cmdlinet cmdline;
    CAPTURE(body, truncated);
    REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
    std::ostringstream output;
    stream_message_handlert messages{output};
    try
    {
      auto model = slang_elaborate(cmdline, messages);
      REQUIRE(reason.empty());
      CHECK_FALSE(model.has_value());
      CHECK(
        output.str().find(
          truncated ? "MaxGenerateStepsExceeded"
                    : "unused compilation-unit checker") != std::string::npos);
    }
    catch(const ebmc_errort &error)
    {
      CAPTURE(error.what());
      REQUIRE_FALSE(reason.empty());
      CHECK(error.exit_code() == 2);
      CHECK(error.what().find(reason) != std::string::npos);
    }
  }
}

TEST_CASE("Property cases number calls in source order", "[ebmc][verilog]")
{
  temporary_filet file{"case-order", ".sv"};
  const auto path = file();
  std::ofstream(path) << R"(
module main(input bit clk,sel,key,d);
  property capA; bit x; (1,x=d) |=> x; endproperty
  property capB; bit y; (1,y=!d) |=> y; endproperty
  property plain; d; endproperty
  p: assert property (@(posedge clk) case(sel) default: capA; key: capB; endcase);
  q: assert property (@(posedge clk) case(sel) default: plain; key: capB; endcase);
endmodule
)";
  const char *argv[] = {"ebmc", "--frontend", "slang-strict", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
  null_message_handlert messages;
  const auto model = slang_elaborate(cmdline, messages);
  REQUIRE(model.has_value());
  std::vector<std::string> ids;
  const auto visit = [&](auto &&self, const exprt &e) -> void
  {
    if(e.id() == ID_sva_local)
      ids.push_back(id2string(e.get(ID_identifier)));
    for(const auto &op : e.operands())
      self(self, op);
  };
  visit(visit, model->symbol_table.lookup_ref("Verilog::main").value);
  const std::string a = "Verilog::$root.main.capA.x::1";
  const std::string b = "Verilog::$root.main.capB.y::";
  const std::vector<std::string> expected = {
    a, a, b + "2", b + "2", b + "4", b + "4"};
  CHECK(ids == expected);
}

TEST_CASE("Unsafe delay bounds never reach synthesis", "[ebmc][verilog]")
{
  const std::string bound =
    GENERATE("[1:$]", "[3:1]", "(-1)", "(2'bxx)", "(64'd4294967297)", "(n)");
  temporary_filet file{"delay-gap", ".sv"};
  const auto path = file();
  std::ofstream(path)
    << "module main(input wire clk, a, b, input bit [3:0] n);\n"
    << "p: assert property (@(posedge clk) a ##" << bound << " b);\n"
    << "endmodule\n";
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(mode, bound);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    null_message_handlert messages;
    try
    {
      const auto model = slang_elaborate(cmdline, messages);
      REQUIRE(cmdline.get_value("frontend") == "slang");
      REQUIRE(model.has_value());
      CHECK(!model->symbol_table.lookup_ref("Verilog::$root.main.p")
               .type.get("#slang_unsupported")
               .empty());
    }
    catch(const ebmc_errort &error)
    {
      CHECK(error.exit_code() == 2);
    }
  }
}

TEST_CASE(
  "Bounded sequence expansion is checked before synthesis",
  "[ebmc][verilog]")
{
  // Inspect the elaboration result only. Expanding these operands in RTL
  // would defeat the purpose of the check.
  const auto control = GENERATE(
    from_range(std::begin(bounded_controls), std::end(bounded_controls)));
  const std::string text = control.text;
  const bool accepted = control.accepted;
  const std::string reason =
    control.first_pass_reason ? control.first_pass_reason : control.reason;
  temporary_filet file{"sequence-cost", ".sv"};
  const auto path = file();
  std::ofstream(path) << "module main(input wire clk, a, b, c);\n"
                      << "localparam int N = 2;\n"
                      << "p: assert property (@(posedge clk) " << text << ");\n"
                      << "endmodule\n";
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(text, mode);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    null_message_handlert messages;
    const bool reject =
      !accepted && cmdline.get_value("frontend") == "slang-strict";
    try
    {
      const auto model = slang_elaborate(cmdline, messages);
      REQUIRE_FALSE(reject);
      REQUIRE(model.has_value());
      const auto &type =
        model->symbol_table.lookup_ref("Verilog::$root.main.p").type;
      const auto unsupported = id2string(type.get("#slang_unsupported"));
      CHECK(
        (accepted ? unsupported.empty()
                  : unsupported.find(reason) != std::string::npos));
    }
    catch(const ebmc_errort &error)
    {
      REQUIRE(reject);
      CHECK(error.exit_code() == 2);
      CHECK(error.what().find(reason) != std::string::npos);
    }
  }
}

TEST_CASE(
  "Named assertion hazards cannot request a native retry",
  "[ebmc][verilog]")
{
  const std::string where =
    GENERATE("unused", "child", "unit", "package", "forward", "unselected");
  const bool child = where == "child";
  const bool package = where == "package";
  const bool forward = where == "forward";
  const bool decoy = where == "unselected";
  const std::string ports = "property named(bit x); x; endproperty\n";
  temporary_filet fixture{"named-port", ".sv"};
  const auto path = fixture();
  std::ofstream(path)
    << (where == "unit" ? ports : "")
    << (package ? "package unused; " + ports + "endpackage\n" : "")
    << (child || decoy ? "module leaf; " + ports + "endmodule\n" : "")
    << "module main(input wire clk,d);\n"
    << (decoy || package || forward
          ? ""
          : "logic [1:0] q; always_latch if (d) {q[1],q[0]} <= {d,d};\n")
    << (where == "unused" ? ports
        : child           ? "leaf u();\n"
                          : "")
    << (forward ? "p: assert property (@(posedge clk) later);\nproperty later; "
                  "d; endproperty\n"
                : "p: assert property (@(posedge clk) d);\n")
    << "endmodule\n";
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(where, mode);
    const char *argv[] = {
      "ebmc", "--top", "main", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
    null_message_handlert messages;
    try
    {
      const auto result = slang_elaborate(cmdline, messages);
      REQUIRE((decoy || package));
      CHECK(result.has_value());
    }
    catch(const ebmc_errort &error)
    {
      REQUIRE_FALSE((decoy || package));
      CHECK(error.exit_code() == 2);
      CAPTURE(error.what());
      CHECK(
        error.what().find(
          forward ? "recursive or forward named assertion"
          : cmdline.get_value("frontend") == "slang-strict"
            ? "always_latch assignment target"
            : "named assertion formal ports") != std::string::npos);
    }
  }
}

TEST_CASE(
  "An incomplete generate hierarchy is screened before retry",
  "[ebmc][verilog]")
{
  const std::string which =
    GENERATE("loop", "child", "bind", "plain", "decoy", "package", "fill");
  const std::string decl =
    which == "fill" ? "property named; bit [3:0] v='1; v==4'd15; endproperty\n"
                    : "property named(bit x); x; endproperty\n";
  const bool retry = which == "plain" || which == "decoy";
  temporary_filet file{"assertion-limit", ".sv"};
  const auto path = file();
  std::ofstream source(path);
  if(which == "package")
    source << "package unused; " << decl << "endpackage\n";
  source << "module main(input wire clk);\n"
         << "for(genvar i=0;i<131073;++i) begin : g\n";
  if(which == "loop" || which == "child" || which == "fill")
    source << "if(i==131072) begin : last\n"
           << (which == "loop" ? decl : "leaf u();\n") << "end\n";
  source << "end\nendmodule\n";
  if(which == "bind")
    source << "bind main leaf u();\n";
  if(which != "plain")
    source << "module leaf; " << decl << "endmodule\n";
  source.close();
  CAPTURE(which);
  const char *argv[] = {
    "ebmc", "--top", "main", "--frontend", "slang", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
  std::ostringstream output;
  stream_message_handlert messages{output};
  try
  {
    auto result = slang_elaborate(cmdline, messages);
    REQUIRE(retry);
    CHECK_FALSE(result.has_value());
    CHECK(output.str().find("MaxGenerateStepsExceeded") != std::string::npos);
    CHECK(messages.get_message_count(messaget::M_WARNING) == 1);
  }
  catch(const ebmc_errort &error)
  {
    CAPTURE(error.what());
    REQUIRE_FALSE(retry);
    CHECK(error.exit_code() == 2);
    CHECK(
      error.what().find("named assertion in incomplete hierarchy") !=
      std::string::npos);
  }
}

TEST_CASE(
  "Constant out-of-range selects retry only when native may read them",
  "[ebmc][verilog]")
{
  // These are frontend-only checks. Never run a native evaluator on them.
  // release, alias and an output clocking variable write a select without an
  // AssignmentExpression; each
  // also appears next to an eligible packed read ("+read").
  const std::string which = GENERATE(
    "pure",
    "noflag",
    "strict",
    "hazard",
    "noclock",
    "release",
    "release+read",
    "alias",
    "alias+read",
    "clockvar",
    "clockvar+read");
  temporary_filet file{"constant-oob", ".sv"};
  const auto path = file();
  std::ofstream source(path);
  const bool lvalue = which.find("release") == 0 ||
                      which.find("alias") == 0 || which.find("clockvar") == 0;
  source << "module main(input bit clk, a, input logic [2:0] t);\n";
  if(!lvalue || which.find("+read") != std::string::npos)
    source << "p: assert property (@(posedge clk) t[3:1] == t[2:0]);\n";
  if(which.find("release") == 0)
    source << "wire [2:0] w = t;\ninitial release w[3];\n";
  if(which.find("alias") == 0)
    source << "wire [2:0] w;\nwire x;\nalias w[3] = x;\n";
  if(which.find("clockvar") == 0)
    source << "clocking cb @(posedge clk); output out_sig = t[3]; "
              "endclocking\n";
  if(which == "hazard")
    source << "q: assert property (@(posedge clk) nexttime[1+2] a);\n";
  if(which == "noclock")
    source << "q: assert property (a |=> a);\n";
  source << "endmodule\n";
  source.close();
  CAPTURE(which);
  std::vector<const char *> argv{
    "ebmc", "--frontend", which == "strict" ? "slang-strict" : "slang"};
  if(which != "noflag")
    argv.push_back("--allow-constant-oob-read");
  argv.push_back(path.c_str());
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(
    int(argv.size()), argv.data(), "(frontend):(allow-constant-oob-read)"));
  std::ostringstream output;
  stream_message_handlert messages{output};
  try
  {
    const auto result = slang_elaborate(cmdline, messages);
    REQUIRE(which == "pure");
    CHECK_FALSE(result.has_value());
    CHECK(
      output.str().find("constant out-of-range select") != std::string::npos);
    CHECK(messages.get_message_count(messaget::M_WARNING) == 1);
  }
  catch(const ebmc_errort &error)
  {
    CAPTURE(error.what());
    REQUIRE(which != "pure");
    CHECK(error.exit_code() == 2);
    CHECK(output.str().find("using --frontend ebmc") == std::string::npos);
    CHECK(
      error.what().find(
        which == "hazard" ? "unsafe temporal bound on retry"
        : lvalue          ? "index-oob"
                          : "range-oob") != std::string::npos);
  }
}

TEST_CASE("A named helper cannot capture the caller's scope", "[ebmc][verilog]")
{
  temporary_filet file{"named-scope", ".sv"};
  const auto path = file();
  std::ofstream(path) << R"(
module main(input wire clk, a);
  property helper; a; endproperty
  property through; helper(); endproperty
  if (1) begin : inner
    property helper; !a; endproperty
    guard: assume property (@(posedge clk) through);
    keep: assert property (@(posedge clk) helper);
  end
endmodule
)";
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(mode);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    null_message_handlert messages;
    const std::string reason = "named assertion scope or arguments";
    try
    {
      const auto model = slang_elaborate(cmdline, messages);
      REQUIRE(cmdline.get_value("frontend") == "slang");
      REQUIRE(model.has_value());
      const auto &symbols = model->symbol_table;
      const auto &g = symbols.lookup_ref("Verilog::$root.main.inner.guard");
      CHECK(g.type.get_bool("#slang_assumption"));
      CHECK(g.type.get("#slang_unsupported") == reason);
      CHECK(symbols.lookup_ref("Verilog::$root.main.inner.keep")
              .type.get("#slang_unsupported")
              .empty());
    }
    catch(const ebmc_errort &error)
    {
      CAPTURE(error.what());
      CHECK(cmdline.get_value("frontend") == "slang-strict");
      CHECK(error.exit_code() == 2);
      CHECK(error.what().find(reason) != std::string::npos);
    }
  }
}

TEST_CASE("Named calls honor scope and expansion limits", "[ebmc][verilog]")
{
  const std::string which =
    GENERATE("doubling", "procedural", "expanded-window");
  const bool doubling = which == "doubling";
  const bool procedural = which == "procedural";
  temporary_filet fixture{"named-calls", ".sv"};
  const auto path = fixture();
  std::ofstream source(path);
  source << "module main(input wire clk,a,b);\n";
  if(doubling)
  {
    source << "sequence s0; a; endsequence\n";
    for(unsigned i = 1; i <= 12; i++)
      source << "sequence s" << i << "; s" << i - 1 << " ##1 s" << i - 1
             << "; endsequence\n";
    source << "guard: assume property (@(posedge clk) s12 |-> b);\n";
  }
  else if(procedural)
    source << "property p; a; endproperty\n"
           << "always @(posedge clk) begin : block_a\n"
           << "guard: assume property (p); end\n";
  else
    source
      << "sequence window; a ##4096 b; endsequence\n"
      << "guard: assume property (@(posedge clk) (a within window) |-> b);\n";
  source << "keep: assert property (@(posedge clk) a || !a); endmodule\n";
  source.close();
  const std::string reason =
    doubling     ? "named assertion expansion exceeds 4096 calls"
    : procedural ? "procedural named assertion"
                 : "repetition expansion exceeds 4096 terms";
  const auto id = procedural ? "Verilog::$root.main.block_a.guard"
                             : "Verilog::$root.main.guard";
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(which, mode);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    null_message_handlert messages;
    try
    {
      const auto model = slang_elaborate(cmdline, messages);
      REQUIRE(cmdline.get_value("frontend") == "slang");
      REQUIRE(model.has_value());
      const auto &type = model->symbol_table.lookup_ref(id).type;
      CHECK(type.get("#slang_unsupported") == reason);
      CHECK(type.get_bool("#slang_assumption"));
    }
    catch(const ebmc_errort &error)
    {
      CAPTURE(error.what());
      CHECK(cmdline.get_value("frontend") == "slang-strict");
      CHECK(error.exit_code() == 2);
      CHECK(error.what().find(reason) != std::string::npos);
    }
  }
}

TEST_CASE(
  "Native retry screens unelaborated assertion dependencies",
  "[ebmc][verilog]")
{
  const std::string which = GENERATE("unit", "inactive", "package", "safe");
  temporary_filet file{"named-retry", ".sv"};
  const auto path = file();
  std::ofstream source(path);
  if(which == "package")
    source
      << "package unused; property check_port(x); x; endproperty endpackage\n";
  if(which == "unit")
    source << "property helper; 1'b1; endproperty\n"
           << "property through; helper(); endproperty\n";
  source << "module main(input wire clk,d);\n"
         << "logic [1:0] q; always_latch if(d) {q[1],q[0]} <= {d,d};\n";
  if(which == "unit")
    source << "p: assert property (@(posedge clk) through);\n"
           << "property helper; d; endproperty\n";
  if(which == "inactive")
    source << "case (4'hf) 4'shf: begin : selected end\n"
           << "default: begin : other leaf u(); end endcase\n";
  source
    << "endmodule\nmodule leaf; property helper(x);x;endproperty endmodule\n";
  source.close();
  const char *argv[] = {
    "ebmc", "--top", "main", "--frontend", "slang", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
  std::ostringstream output;
  stream_message_handlert messages{output};
  CAPTURE(which);
  try
  {
    const auto result = slang_elaborate(cmdline, messages);
    REQUIRE(which == "safe");
    CHECK_FALSE(result.has_value());
    CHECK(output.str().find("using --frontend ebmc") != std::string::npos);
  }
  catch(const ebmc_errort &error)
  {
    CAPTURE(error.what());
    REQUIRE(which != "safe");
    CHECK(error.exit_code() == 2);
    CHECK(
      error.what().find(
        which == "unit" ? "compilation-unit assertion on retry"
                        : "named assertion formal ports") != std::string::npos);
  }
}

static void
require_lowering_gap(const std::string &source, const std::string &reason)
{
  temporary_filet fixture{"call-gap", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << source;
  // Inspect the retry decision without invoking the native RTL builder.
  for(const auto *frontend : {"slang", "slang-strict"})
  {
    CAPTURE(frontend);
    const char *argv[] = {"ebmc", "--frontend", frontend, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    std::ostringstream output;
    stream_message_handlert messages{output};
    if(cmdline.get_value("frontend") == "slang")
    {
      CHECK_FALSE(slang_elaborate(cmdline, messages).has_value());
      CHECK(messages.get_message_count(messaget::M_WARNING) == 1);
      CHECK(output.str().find(reason) != std::string::npos);
    }
    else
    {
      try
      {
        slang_elaborate(cmdline, messages);
        FAIL("Strict mode must reject the unsupported construct");
      }
      catch(const ebmc_errort &error)
      {
        CHECK(error.exit_code() == 2);
        CHECK(error.what().find(reason) != std::string::npos);
      }
    }
  }
}

TEST_CASE(
  "Attributes native ignores are ignored without losing a verdict",
  "[ebmc][verilog]")
{
  // Each placement of an attribute native ignores (keep, dont_touch), with
  // and without a property slang cannot lower (a four-state value from
  // another module).
  const std::string placement = GENERATE(
    "decl", "instance", "definition", "inert-only", "active-dup", "inert-dup");
  const bool gap = GENERATE(false, true);
  CAPTURE(placement, gap);
  std::string text = "module child(input wire a, output wire q);\n"
                     "  assign q = a;\nendmodule\n";
  text += placement == "definition" ? "(* keep *) module main" : "module main";
  text += "(input wire clk, a);\n  wire q;\n";
  text += placement == "instance" ? "  (* keep *) child c(a, q);\n"
                                  : "  child c(a, q);\n";
  if(placement == "decl")
    text += "  (* keep *) wire r = a;\n";
  else if(placement == "inert-only")
    text += "  (* keep, dont_touch *) wire r = a;\n";
  else if(placement == "active-dup")
    text += "  (* anyconst, keep, anyconst *) wire r;\n";
  else if(placement == "inert-dup")
    text += "  (* keep, keep, anyconst *) wire r;\n";
  text += gap ? "  p: assert property (@(posedge clk) a |=> q);\n"
              : "  p: assert property (@(posedge clk) a == a);\n";
  text += "endmodule\n";
  temporary_filet file{"inert-attribute", ".sv"};
  const auto path = file();
  std::ofstream(path) << text;
  // Only an active duplicate keeps the duplicate-policy rejection; slang's
  // own duplicate-attribute warning is not enabled by default.
  const bool duplicate = placement == "active-dup";
  const auto line_of = [&text](const std::string &needle)
  {
    const auto at = text.find(needle);
    REQUIRE(at != std::string::npos);
    return std::to_string(1 + std::count(text.begin(), text.begin() + at, '\n'));
  };
  for(const auto *mode : {"slang", "slang-strict"})
  {
    CAPTURE(mode);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    std::ostringstream output;
    stream_message_handlert messages{output};
    if(cmdline.get_value("frontend") == "slang-strict" && (duplicate || gap))
    {
      // Strict rejects the active duplicate or the property.
      try
      {
        slang_elaborate(cmdline, messages);
        FAIL("strict accepted an unsupported design");
      }
      catch(const ebmc_errort &error)
      {
        CHECK(error.exit_code() == 2);
        if(duplicate)
          CHECK(
            error.what().find("duplicate declaration attributes") !=
            std::string::npos);
        else
        {
          // The rejected property is p, an assertion.
          CHECK(error.what().find("property Assert") != std::string::npos);
          CHECK(
            id2string(error.location().get_line()) ==
            line_of("  p: assert property"));
        }
      }
      continue;
    }
    // The no-loss gap names the property kind and points at the attribute.
    const std::string reason =
      duplicate ? "duplicate declaration attributes"
      : gap ? "attribute keep with an unsupported property Assert at "
            : "";
    const auto model = slang_elaborate(cmdline, messages);
    if(!reason.empty())
    {
      // The whole design goes to native: no property becomes UNSUPPORTED.
      CHECK_FALSE(model.has_value());
      CHECK(output.str().find(reason) != std::string::npos);
      if(gap && !duplicate)
        CHECK(
          output.str().find(
            ":" + line_of("(* keep") + " not supported; using --frontend ebmc") !=
          std::string::npos);
      continue;
    }
    REQUIRE(model.has_value());
    CHECK(output.str().find("not supported") == std::string::npos);
    const auto &p = model->symbol_table.lookup_ref("Verilog::$root.main.p");
    CHECK(p.type.get("#slang_unsupported").empty());
    // Admitting the inert duplicate keeps the active attribute.
    if(placement == "inert-dup")
      CHECK(
        model->symbol_table.lookup_ref("Verilog::$root.main.r")
          .type.get("#verilog_any") == "anyconst");
  }
}

TEST_CASE(
  "An enumerator only a property declares keeps its gap property-local",
  "[ebmc][verilog]")
{
  // shape: field = an enum in a struct field of a property local (slang
  // scopes it to the struct, so no module pass declares it); inline = an
  // enum property local (its values are module members); module = a module
  // enum. The last two used to send the whole design to native.
  const std::string shape = GENERATE("field", "field-reversed", "inline", "module");
  CAPTURE(shape);
  const std::string local = shape == "inline"
                              ? "enum bit [1:0] {A = 2'd1, B} v;"
                              : "struct packed { enum bit [1:0] {A = 2'd1, "
                                "B} e; } v;";
  std::string text = "module main(input bit clk, a);\n";
  if(shape == "module")
    text += "  typedef enum bit [1:0] {M = 2'd1, N} m_t;\n  m_t m;\n";
  else
    text += "  property p_enum;\n    " + local + "\n    a |-> a;\n"
            "  endproperty\n";
  const std::string used = shape == "module"
                             ? "  p1: assert property (@(posedge clk) a);\n"
                             : "  p1: assert property (@(posedge clk) p_enum);\n";
  const std::string cover = "  cover property (@(posedge clk) a);\n";
  text += shape == "field-reversed" ? cover + used : used + cover;
  text += "  ok: assert property (@(posedge clk) a || !a);\nendmodule\n";
  temporary_filet file{"enum-scope", ".sv"};
  const auto path = file();
  std::ofstream(path) << text;
  const bool local_gap = shape == "field" || shape == "field-reversed";
  for(const auto *mode : {"slang", "slang-strict"})
  {
    CAPTURE(mode);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    std::ostringstream output;
    stream_message_handlert messages{output};
    if(cmdline.get_value("frontend") == "slang-strict")
    {
      try
      {
        slang_elaborate(cmdline, messages);
        FAIL("strict accepted an unsupported design");
      }
      catch(const ebmc_errort &error)
      {
        CHECK(error.exit_code() == 2);
        CHECK(
          error.what().find(
            shape == "module"   ? "unlabeled cover property"
            : shape == "inline" ? "type <error>"
                                : "enum initializer") != std::string::npos);
      }
      continue;
    }
    const auto model = slang_elaborate(cmdline, messages);
    if(local_gap)
    {
      // As before compilation-unit and initializer widening: the gaps stay
      // with their properties and the rest of the design is lowered.
      REQUIRE(model.has_value());
      CHECK(output.str().find("using --frontend ebmc") == std::string::npos);
      const auto &symbols = model->symbol_table;
      CHECK(
        symbols.lookup_ref("Verilog::$root.main.p1")
          .type.get("#slang_unsupported") == "unregistered enum type");
      CHECK(
        symbols.lookup_ref("Verilog::$root.main.cover.1")
          .type.get("#slang_unsupported") == "unlabeled cover property");
      CHECK(symbols.lookup_ref("Verilog::$root.main.ok")
              .type.get("#slang_unsupported")
              .empty());
      continue;
    }
    // A widened enumerator next to a property gap still retries whole.
    CHECK_FALSE(model.has_value());
    CHECK(
      output.str().find("enum initializer with an unsupported ") !=
      std::string::npos);
  }
}

TEST_CASE(
  "Asynchronous resets lower only in the recognized shape",
  "[ebmc][verilog]")
{
  struct shapet
  {
    const char *name, *process, *property, *reason; // reason: "" = lowered
  };
  const shapet shape = GENERATE(
    shapet{"posedge", "@(posedge clk or posedge rst) if(rst)", "b |-> a", ""},
    shapet{"negedge", "@(posedge clk or negedge rn) if(!rn)", "b |-> a", ""},
    shapet{"reversed", "@(negedge rn or posedge clk) if(!rn)", "b |-> a", ""},
    // A known zero literal is recognized, unsized or sized; the strict
    // branch below requires a model for both.
    shapet{"zero", "@(posedge clk or negedge rn) if(rn == 0)", "b |-> a", ""},
    shapet{
      "zero-sized",
      "@(posedge clk or negedge rn) if(rn == 1'b0)",
      "b |-> a",
      ""},
    shapet{
      "zero-cast",
      "@(posedge clk or negedge rn) if(rn == 1'(0))",
      "b |-> a",
      "non-single-clock posedge"},
    shapet{"named", "@(posedge clk or posedge rst) if(rst)", "named", ""},
    shapet{
      "disable",
      "@(posedge clk or posedge rst) if(rst)",
      "disable iff (rst) b |-> a",
      ""},
    shapet{
      "one",
      "@(posedge clk or negedge rn) if(rn == 1)",
      "b |-> a",
      "non-single-clock posedge"},
    shapet{
      "unknown",
      "@(posedge clk or negedge rn) if(rn == 1'bx)",
      "b |-> a",
      "non-single-clock posedge"},
    shapet{
      "polarity",
      "@(posedge clk or posedge rst) if(!rst)",
      "b |-> a",
      "non-single-clock posedge"},
    shapet{
      "clock-edge",
      "@(negedge clk or posedge rst) if(rst)",
      "b |-> a",
      "non-single-clock posedge"},
    shapet{
      "past", "@(posedge clk or posedge rst) if(rst)", "b |-> $past(a)", ""},
    shapet{"next", "@(posedge clk or posedge rst) if(rst)", "b |=> a", ""},
    shapet{
      "register-disable",
      "@(posedge clk or posedge rst) if(rst)",
      "disable iff (b) b |-> a",
      ""},
    shapet{
      "call-disable",
      "@(posedge clk or posedge rst) if(rst)",
      "disable iff ($sampled(rst)) b |-> a",
      ""},
    shapet{
      "second-before",
      "@(posedge clk or posedge rst) if(rst)",
      "second",
      "non-single-clock posedge"},
    shapet{
      "second-after",
      "@(posedge clk or posedge rst) if(rst)",
      "second",
      "non-single-clock posedge"});
  CAPTURE(shape.name);
  const std::string name = shape.name;
  const std::string second = "  reg c; always_ff @(posedge rst) c <= a;\n";
  std::string text = "module main(input clk, rst, rn, a);\n  reg b;\n";
  if(name == "second-before")
    text += second;
  text += std::string("  always_ff ") + shape.process + " b <= 0; else b <= a;\n";
  if(name == "second-after")
    text += second;
  const std::string property = shape.property;
  if(property == "named")
    text += "  property prop;\n"
            "    @(posedge clk) disable iff (rst) b |-> a;\n"
            "  endproperty\n  p: assert property(prop);\n";
  else
    text += "  p: assert property(@(posedge clk) " +
            (property == "second" ? std::string("b |-> a") : property) + ");\n";
  text += "endmodule\n";
  temporary_filet file{"async-reset", ".sv"};
  const auto path = file();
  std::ofstream(path) << text;
  const std::string reason = shape.reason;
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(mode);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):(slang-clock-mode):"));
    cmdline.set("slang-clock-mode", "single");
    std::ostringstream output;
    stream_message_handlert messages{output};
    if(cmdline.get_value("frontend") == "slang-strict")
    {
      if(reason.empty())
      {
        REQUIRE(slang_elaborate(cmdline, messages).has_value());
        CHECK(output.str().find("not supported") == std::string::npos);
        continue;
      }
      try
      {
        slang_elaborate(cmdline, messages);
        FAIL("strict accepted an unrecognized reset shape");
      }
      catch(const ebmc_errort &error)
      {
        CHECK(error.exit_code() == 2);
        CHECK(error.what().find(reason) != std::string::npos);
      }
      continue;
    }
    if(reason == "non-single-clock posedge")
    {
      require_clock_error(cmdline, "clock");
      continue;
    }
    CHECK(slang_elaborate(cmdline, messages).has_value());
    if(!reason.empty())
      CHECK(output.str().find(reason) != std::string::npos);
    else
      CHECK(output.str().find("not supported") == std::string::npos);
  }
}

TEST_CASE(
  "A zero delay lowers only for the only time-0 writer",
  "[ebmc][verilog]")
{
  struct shapet
  {
    const char *name, *items;
    bool lowered;
    std::string modules;
    // Strict mode stops first on this slang diagnostic (port coercion is a
    // default warning, an error under -Werror); relaxed mode keeps the gap.
    std::string strict;
    const char *ports = "input bit clk, d";
  };
  // Children for the port-alias shapes; each is instantiated by its shape.
  const char *fsm = "module fsm(input bit clk, s, output bit o);\n"
                    "  bit st, n;\n  always_comb n = s | st;\n"
                    "  always_ff @(posedge clk) st <= n & s;\n"
                    "  assign o = s;\nendmodule\n";
  const char *loop =
    "module loop(clk, q);\n  input bit clk;\n  output q;\n  reg q;\n"
    "  initial begin #0 q = 1'b1; end\n"
    "  always @(posedge clk) q <= q;\nendmodule\n";
  const shapet shape = GENERATE_COPY(
    shapet{"initial", "initial begin #0 a = 1'b1; #0 b <= 1'b0; end", true},
    shapet{"edge-writer",
           "initial #0 a = 1'b1; always @(posedge clk) a <= ~a;", true},
    shapet{"one", "initial #1 a = 1'b1;", false},
    shapet{"always", "always @(posedge clk) #0 a = 1'b1;", false},
    shapet{"non-assignment", "initial #0 if(d) a = 1'b1;", false},
    shapet{"select", "initial #0 m[0] = 1'b1;", false},
    shapet{"two-blocks", "initial a = 1'b0; initial #0 a = 1'b1;", false},
    shapet{"same-block", "initial begin #0 a = 1'b1; a = 1'b0; end", false},
    shapet{"initializer", "initial #0 c = 1'b1;", false},
    shapet{"level-writer", "always @* if(d) a = 1'b0; initial #0 a = 1'b1;",
           false},
    shapet{"increment", "initial begin #0 a = 1'b1; a++; end", false},
    shapet{"mixed-block", "initial begin #0 a = 1'b1; b = 1'b0; end", false},
    shapet{"other-initial-read", "initial #0 a = 1'b1; initial b = a;", false},
    shapet{"comb-read-to-initial",
           "initial #0 a = 1'b1; wire y = a; initial b = y;", false},
    shapet{"comb-clock",
           "initial #0 a = 1'b1; wire y = a; always @(posedge y) b <= d;",
           false},
    shapet{"variable-rhs", "initial #0 a = d;", false},
    shapet{"compound", "initial #0 a |= 1'b1;", false},
    shapet{"intra-delay", "initial #0 a = #1 1'b1;", false},
    shapet{"index-read",
           "initial #0 a = 1'b1; wire y = a; initial m[y] = 1'b1;", false},
    shapet{"read-after-write",
           "reg f; initial #0 a = 1'b1; initial begin b = 1'b0; f = b; end",
           false},
    shapet{"constant-initial",
           "reg f; initial #0 a = 1'b1; initial begin b = 1'b0; f = 1'b1; end",
           true},
    shapet{"self-read", "reg f; initial #0 a = 1'b1; initial f = f + 1'b1;",
           false},
    shapet{"default-disable",
           "initial #0 a = 1'b1; default disable iff (a); "
           "q: assert property (@(posedge clk) disable iff (1'b0) d);",
           false},
    shapet{"comb-read", "initial #0 a = 1'b1; wire y = a;", true},
    shapet{"input-alias",
           "initial #0 a = 1'b1; wire o; fsm u(.clk(clk), .s(a), .o(o));",
           true, fsm},
    shapet{"input-chain", "initial #0 a = 1'b1; mid u(.s(a));", true,
           "module leaf(input bit s);\n  wire y = s;\nendmodule\n"
           "module mid(input bit s);\n  leaf u(.s(s));\nendmodule\n"},
    shapet{"output-alias", "wire w; loop u(.clk(clk), .q(w)); wire y = w;",
           true, loop},
    shapet{"alias-initial", "initial #0 a = 1'b1; rd u(.s(a));", false,
           "module rd(input bit s);\n  bit r;\n  initial r = s;\n"
           "endmodule\n"},
    shapet{"alias-event", "initial #0 a = 1'b1; ev u(.s(a));", false,
           "module ev(input bit s);\n  bit r;\n"
           "  always @(posedge s) r <= 1'b1;\nendmodule\n"},
    shapet{"alias-assert", "initial #0 a = 1'b1; as u(.clk(clk), .s(a));",
           false,
           "module as(input bit clk, s);\n"
           "  q: assert property (@(posedge clk) s);\nendmodule\n"},
    shapet{"alias-written",
           "wire w; loop u(.clk(clk), .q(w)); assign w = d;", false, loop,
           "output net port 'w' coerced to 'inout'"},
    shapet{"two-drivers",
           "wire w; loop u(.clk(clk), .q(w)); loop v(.clk(clk), .q(w));",
           false, loop},
    shapet{"expression-actual",
           "initial #0 a = 1'b1; wire o; fsm u(.clk(clk), .s(~a), .o(o));",
           false, fsm},
    shapet{"primitive-driver",
           "wire w; loop u(.clk(clk), .q(w)); bufif1 g(w, d, d);", false,
           loop, "output net port 'w' coerced to 'inout'"},
    shapet{"input-port-actual", "loop u(.clk(clk), .q(d));", false, loop,
           "", "input wire clk, d"},
    shapet{"driven-input-alias",
           "initial #0 a = 1'b1; mid mi(.clk(clk), .s(a));", false,
           std::string(loop) +
             "module mid(input wire clk, s);\n  wire y = s;\n"
             "  loop u(.clk(clk), .q(s));\nendmodule\n"},
    shapet{"unconnected-output", "loop u(.clk(clk), .q());", false, loop},
    shapet{"coerced-clock",
           "initial #0 a = 1'b1; assign clk = a; "
           "always @(posedge clk) b <= 1'b1;",
           false, "", "input net port 'clk' coerced to 'inout'",
           "input wire clk, d"},
    shapet{"inout", "wire w; loop u(.clk(clk), .q(w)); io v(.x(w));",
           false,
           std::string(loop) + "module io(inout wire x);\nendmodule\n",
           "output net port 'w' coerced to 'inout'"});
  CAPTURE(shape.name);
  std::string text = shape.modules + "module main(" + shape.ports +
                     ");\n  reg a, b;\n"
                     "  reg [1:0] m;\n  reg c = 1'b0;\n  ";
  text += std::string(shape.items) + "\n";
  // The check names no variable a #0 statement could write.
  text += "  p: assert property (@(posedge clk) d || !d);\n";
  const bool gap = GENERATE(false, true);
  if(gap)
    text += "  cover property (@(posedge clk) d);\n";
  text += "endmodule\n";
  CAPTURE(gap);
  temporary_filet file{"zero-delay", ".sv"};
  const auto path = file();
  std::ofstream(path) << text;
  for(const auto *mode : {"slang-strict", "slang"})
  {
    CAPTURE(mode);
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):(slang-clock-mode):"));
    cmdline.set("slang-clock-mode", "single");
    std::ostringstream output;
    stream_message_handlert messages{output};
    const std::string reason = !shape.lowered ? "statement Timed"
                               : gap ? "unlabeled cover property"
                                     : "";
    if(cmdline.get_value("frontend") == "slang-strict")
    {
      if(reason.empty())
      {
        REQUIRE(slang_elaborate(cmdline, messages).has_value());
        continue;
      }
      try
      {
        slang_elaborate(cmdline, messages);
        FAIL("strict accepted an unsupported design");
      }
      catch(const ebmc_errort &error)
      {
        CHECK(error.exit_code() == 2);
        // Strict may reject the invalid default disable first.
        if(std::string(shape.name) != "default-disable")
          CHECK(
            error.what().find(shape.strict.empty() ? reason : shape.strict) !=
            std::string::npos);
      }
      continue;
    }
    const std::string name = shape.name;
    if(name == "comb-clock" || name == "alias-event" || name == "coerced-clock")
    {
      require_clock_error(cmdline, "derived clock");
      continue;
    }
    const auto model = slang_elaborate(cmdline, messages);
    if(!shape.lowered || gap)
    {
      // The whole design goes to native, as it did before.
      CHECK_FALSE(model.has_value());
      CHECK(
        output.str().find(
          shape.lowered ? "zero-delay initial assignment with an unsupported"
                        : "statement Timed") != std::string::npos);
      continue;
    }
    REQUIRE(model.has_value());
    CHECK(output.str().find("not supported") == std::string::npos);
  }
}

TEST_CASE(
  "Assertion local effects require whole-design recovery",
  "[ebmc][verilog]")
{
  const std::string prefix = R"(
module main(input bit clk, d);
  bit q;
  function automatic bit touch();
    q = d;
    return 1;
  endfunction
  property test;
)";
  const std::string suffix = R"(
  endproperty
  guard: assume property (@(posedge clk) test);
  keep: assert property (@(posedge clk) !q);
endmodule
)";
  require_lowering_gap(
    prefix + "bit v = touch(); v;" + suffix,
    "side effect in assertion local initializer");
  require_lowering_gap(
    prefix + "bit v; (1,v=$unsigned(touch())) |-> v;" + suffix,
    "side effect in sequence match action");
}

TEST_CASE(
  "Rejected assertion locals leave no orphan symbols",
  "[ebmc][verilog]")
{
  const std::string which = GENERATE(
    "self",
    "later",
    "earlier",
    "late-type",
    "body",
    "retry",
    "fill-init",
    "fill-match",
    "fill-field",
    "fill-nested",
    "fill-retry",
    "fill-write-retry",
    "operation",
    "operation-retry",
    "operation-init-retry");
  const bool op_retry =
    which == "operation-retry" || which == "operation-init-retry";
  const bool fill = which.rfind("fill-", 0) == 0;
  const bool earlier = which == "earlier";
  // A widened latch would ask for a native retry. Native must not decide
  // these locals, so the property is unsupported and the others remain.
  const bool latch =
    which == "retry" || which == "fill-retry" || which == "fill-write-retry";
  const std::string reason =
    which == "operation"   ? "widened assertion local operation"
    : fill                 ? "widened assertion local fill"
    : which == "late-type" ? "aggregate or signed assertion local"
    : which == "body"      ? "named assertion body"
                           : "shadowed assertion local initializer";
  temporary_filet fixture{"assertion-scope", ".sv"};
  const auto path = fixture();
  std::ofstream src(path);
  if(op_retry)
    src << "checker unused_chk; endchecker\n";
  src << "module main(input bit clk, a, x);\n";
  if(latch)
    src << "logic q; always_latch if(a) q <= x;\n";
  src << "property test; ";
  if(which == "late-type")
    src << "bit x; bit signed [2:0] y; (1,x=a,y=0) |-> x;";
  else if(which == "body")
    src << "bit x = a; if (x) a else !a;";
  else if(which == "operation-init-retry")
    src << "bit [3:0] x=3'd7 + 3'd1; x==4'd8;";
  else if(which == "operation" || which == "operation-retry")
    src << "bit [3:0] x; (1, x=3'd7 + 3'd1) |-> x==4'd8;";
  else if(which == "fill-init" || which == "fill-retry")
    src << "bit [3:0] x = '1; x==4'd15;";
  else if(which == "fill-match" || which == "fill-write-retry")
    src << "bit [3:0] x; (1,x='1) |-> x==4'd15;";
  else if(which == "fill-field")
    src << "bit [3:0] x; (1,x[2:1]='1) |-> x[2:1]==2'd3;";
  else if(which == "fill-nested")
    src << "bit [3:0] x; (1,x=('1 ^ 4'd1)) |-> x==4'd14;";
  else if(which == "later")
    src << "bit y=x, x=a; y;";
  else if(earlier)
    src << "bit x=a, y=x; y;";
  else
    src << "bit x=x; x;";
  src << " endproperty\n"
         "guard: assume property (@(posedge clk) test);\n"
         "keep: assert property (@(posedge clk) a || !a); endmodule\n";
  src.close();
  for(const auto *mode : {"slang-strict", "slang"})
  {
    const char *argv[] = {"ebmc", "--frontend", mode, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    const bool strict = cmdline.get_value("frontend") == "slang-strict";
    if((op_retry || latch) && strict)
      continue;
    CAPTURE(which, mode);
    null_message_handlert messages;
    try
    {
      const auto model = slang_elaborate(cmdline, messages);
      REQUIRE(model.has_value());
      REQUIRE((earlier || (!strict && !op_retry)));
      const auto &symbols = model->symbol_table;
      if(!fill && which != "operation")
        for(auto name : {"test", "test.x", "test.y"})
          CHECK(
            symbols.has_symbol(std::string("Verilog::$root.main.") + name) ==
            earlier);
      const auto &guard = symbols.lookup_ref("Verilog::$root.main.guard").type;
      CHECK(guard.get("#slang_unsupported") == (earlier ? "" : reason));
      if(!earlier)
        CHECK(guard.get_bool("#slang_assumption"));
      CHECK(symbols.lookup_ref("Verilog::$root.main.keep")
              .type.get("#slang_unsupported")
              .empty());
    }
    catch(const ebmc_errort &error)
    {
      CAPTURE(error.what());
      REQUIRE((!earlier && (strict || op_retry)));
      CHECK(error.exit_code() == 2);
      CHECK(
        error.what().find(
          op_retry ? "widened assertion local operation on retry" : reason) !=
        std::string::npos);
    }
  }
}

TEST_CASE("Assertion actions require a whole-design retry", "[ebmc][verilog]")
{
  require_lowering_gap(
    R"(
module main(input wire clk);
  bit q = 0;
  function automatic bit touch();
    q = 1;
    return 1;
  endfunction
  always @(posedge clk) begin
    cover(touch());
    p: assert(!q);
  end
endmodule
)",
    "call in immediate assertion");
  // Even an unsupported temporal property must not hide an RTL write.
  require_lowering_gap(
    R"(
module main(input wire clk, a, b);
  bit failed;
  always @(posedge clk)
    assert property (a |-> b) else failed <= 1'b1;
endmodule
)",
    "assertion action");
  require_lowering_gap(
    R"(
module main(input wire clk, a);
  bit ok;
  always @(posedge clk)
    assert(a) ok = 1'b1;
endmodule
)",
    "assertion action");
}

TEST_CASE(
  "Recursive early returns stop before RTL expansion",
  "[ebmc][verilog]")
{
  const std::string reason = "recursive call chain with early return";
  require_lowering_gap(
    R"(
module main(input wire clk);
  function automatic bit even(input int n);
    if(n==0) return 1;
    return odd(n-1);
  endfunction
  function automatic bit odd(input int n);
    if(n==0) return 0;
    return even(n-1);
  endfunction
  wire y = odd(3);
  p: assert property (@(posedge clk) y);
endmodule
)",
    reason);
  require_lowering_gap(
    R"(
module main;
  function automatic int f(input int n);
    f = n == 0 ? 0 : f(n-1)+1;
  endfunction
  wire [31:0] y = f(3);
endmodule
)",
    reason);
  require_lowering_gap(
    R"(
module main;
  function automatic int f(input int n);
    if(n == 0) return n == 0 ? 0 : f(n-1);
    else return f(n-1)+1;
  endfunction
  wire [31:0] y = f(3);
endmodule
)",
    "recursive conditional expression");
}

TEST_CASE(
  "Subroutine outputs are defined before use and copy-out",
  "[ebmc][verilog]")
{
  require_lowering_gap(
    R"(
module main(input int a);
  function automatic int f(input int v, output int q);
    f = q;
    q = v;
  endfunction
  int y, z;
  always_comb y = f(a,z);
endmodule
)",
    "read before local assignment");
  require_lowering_gap(
    R"(
module main(input bit c);
  task t(input bit flag, output int q);
    if(flag) return;
    q = 1;
  endtask
  int y;
  always_comb t(c,y);
endmodule
)",
    "unassigned output argument");
  require_lowering_gap(
    R"(
module main(input bit c);
  function automatic int f(input bit flag);
    if(flag) f = 1;
  endfunction
  wire [31:0] y = f(c);
endmodule
)",
    "unassigned function result");
}

TEST_CASE("A nested static local marks its function", "[ebmc][verilog]")
{
  temporary_filet fixture{"nested-static", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << R"(
module main(input int a);
  function automatic int f(input int v);
    begin : inner
      static int x;
      x = v;
      f = x;
    end
  endfunction
  wire [31:0] y = f(a);
endmodule
)";
  const char *argv[] = {"ebmc", "--frontend", "slang-strict", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
  null_message_handlert messages;
  const auto model = slang_elaborate(cmdline, messages);
  REQUIRE(model.has_value());
  const auto &function =
    model->symbol_table.lookup_ref("Verilog::$root.main.f");
  CHECK(function.type.get_bool("verilog_has_static_locals"));
}

TEST_CASE(
  "Undriven overrides preserve sibling identity and read masks",
  "[ebmc][verilog]")
{
  temporary_filet fixture{"verilog-hierarchy", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << R"(
module child(output wire q);
  wire floating;
  assign q = floating;
endmodule
module source(inout wire pad);
  assign pad = 1'b1;
endmodule
module main(input wire d, output wire a,b,y);
  child left(.q(a)), right(.q(b));
  wire bus;
  source s(bus);
  wire [3:0] partial;
  wire unused;
  assign partial[1:0] = {d,d};
  (* anyconst *) wire held;
  (* anyseq *) wire fresh;
  assign y = partial[3] ^ held ^ fresh ^ bus;
endmodule
)";

  using mode = verilog_undriven_modet;
  for(const auto *frontend : {"ebmc", "slang-strict"})
    for(bool global_const : {false, true})
    {
      CAPTURE(frontend, global_const);
      const char *argv[] = {
        "ebmc",
        "--frontend",
        frontend,
        "--top",
        "main",
        "--undriven",
        global_const ? "const" : "seq",
        path.c_str()};
      cmdlinet cmdline;
      REQUIRE_FALSE(cmdline.parse(8, argv, "(frontend):(top):(undriven):"));
      null_message_handlert messages;
      verilog_ebmc_languaget language{cmdline, messages};
      if(cmdline.get_value("frontend") == "slang-strict")
        language.typed_frontend = slang_elaborate;
      const auto opposite = global_const ? mode::SEQ : mode::CONST;
      std::map<std::string, std::string> reported;
      auto system = language.transition_system(
        [&](const auto &nets)
        {
          for(const auto &net : nets)
          {
            CHECK(id2string(net.location.get_file()) == path);
            CHECK(reported.emplace(net.name, id2string(net.location.get_line()))
                    .second);
          }
        },
        {{"main.left.floating", opposite},
         {"main.held", mode::SEQ},
         {"main.fresh", mode::CONST}});
      REQUIRE(system);
      REQUIRE(reported.size() == 2);
      CHECK(reported.at("main.right.floating") == "3");
      CHECK(reported.at("main.partial[3]") == "13");
      const auto &symbols = system->symbol_table.symbols;
      const auto has_state = [&](const std::string &net)
      {
        auto it = symbols.find("Verilog::$root.main." + net);
        return it != symbols.end() && it->second.is_state_var;
      };
      CHECK(has_state("left.floating::undriven_0") == !global_const);
      CHECK(has_state("right.floating::undriven_0") == global_const);
      CHECK(has_state("partial::undriven_2") == global_const);
      CHECK(has_state("held::undriven_0"));
      CHECK_FALSE(has_state("fresh::undriven_0"));
      for(const auto *bad :
          {"main.partial", "main.left.q", "main.bus", "main.missing"})
      {
        CAPTURE(bad);
        try
        {
          language.transition_system({}, {{bad, opposite}});
          FAIL("accepted invalid override");
        }
        catch(const ebmc_errort &e)
        {
          CHECK(e.exit_code() == 2);
          CHECK(e.what().find(bad) != std::string::npos);
        }
      }
    }
}

TEST_CASE("Resident Slang clock mode belongs to the design", "[ebmc][resident]")
{
  register_language(new_verilog_language);
  format_hooks();
  null_message_handlert messages;
  temporary_filet fixture{"clocks", ".sv"};
  std::ofstream(fixture()) << R"(
module leaf(input wire clk, output bit q);
  always_ff @(posedge clk) q <= !q;
endmodule
module main(input wire a, b);
  bit x, y;
  wire alias_b = b;
  leaf u(a, x), v(alias_b, y);
  equal: assert property (@(posedge a) x == y);
endmodule
)";
  resident_open_optionst options;
  options.files = {fixture()};
  using mode = resident_open_optionst::clock_modet;
  const auto open = [&]
  { return resident_sessiont::open(options, messages, "slang-strict"); };
  options.slang_clock_mode = mode::single;
  CHECK(std::holds_alternative<resident_errort>(open()));
  options.slang_clock_mode = GENERATE(mode::auto_mode, mode::multi);
  auto session = std::get<std::unique_ptr<resident_sessiont>>(open());
  resident_check_requestt request;
  request.bound = 3;
  request.trace = true;
  auto result =
    std::get<resident_check_resultt>(session->check(request, messages));
  REQUIRE(result.exit_code == 10);
  REQUIRE(result.properties.size() == 1);
  REQUIRE(result.properties.front().witness_trace.has_value());
  CHECK_FALSE(result.properties.front().witness_trace->slots.empty());
}

TEST_CASE("Resident slang injections use the open design", "[ebmc][resident]")
{
  register_language(new_verilog_language);
  format_hooks();
  using status = resident_propertyt::statust;
  using session = std::unique_ptr<resident_sessiont>;
  using kind = resident_errort::kindt;
  null_message_handlert messages;
  temporary_filet fixture{"resident", ".sv"};
  resident_open_optionst options;
  options.live = GENERATE(false, true);
  options.files = {fixture()};
  options.allow_constant_oob_read = true;
  const auto mode = GENERATE(as<std::string>{}, "slang", "slang-strict");
  std::ofstream(fixture()) << R"(
module main(input wire clk, input bit d);
  bit q = 0;
  always_ff @(posedge clk) q <= d;
  clocking cb @(posedge clk); endclocking
  zero: assert property (@(posedge clk) !q);
endmodule
)";
  auto opened = resident_sessiont::open(options, messages, mode);
  REQUIRE(std::holds_alternative<session>(opened));
  auto &s = std::get<session>(opened);
  std::ofstream(fixture()) << "module main; endmodule\n";

  resident_check_requestt request;
  request.bound = 2;
  request.inject = {{"main", "cb: assert property (@(posedge clk) d);"}};
  CHECK(
    std::get<resident_errort>(s->model(request, messages)).kind ==
    kind::BAD_REQUEST);
  const auto clash = std::get<resident_errort>(s->check(request, messages));
  CHECK(clash.kind == kind::BAD_REQUEST);
  CHECK(clash.message.find("label already declared: cb") != std::string::npos);
  request.inject = {
    {"main", "limit: assume property (@(posedge clk) !d);"},
    {"main", "safe: assert property (@(posedge clk) !q);"}};
  auto result = std::get<resident_check_resultt>(s->check(request, messages));
  REQUIRE(result.properties.size() == 3);
  CHECK(result.properties[0].status == status::PROVED_WITH_BOUND);
  CHECK(result.properties[1].name == "main.limit");
  CHECK(result.properties[1].status == status::ASSUMED);
  CHECK(result.properties[2].name == "main.safe");
  CHECK(result.properties[2].status == status::PROVED_WITH_BOUND);

  request.inject = {
    {"main", "guard: assume property (@(posedge clk) $onehot0({d,1'b1}));"}};
  auto guarded = std::get<resident_check_resultt>(s->check(request, messages));
  REQUIRE(guarded.properties.size() == 2);
  CHECK(guarded.properties[0].status == status::PROVED_WITH_BOUND);
  CHECK(guarded.properties[1].status == status::ASSUMED);

  request.inject = {
    {"main",
     "guard: assume property (@(posedge clk) $countbits(d,1'b1) == 0);"}};
  auto model = s->model(request, messages);
  if(mode == "slang-strict")
  {
    CHECK(std::get<resident_errort>(model).kind == kind::BAD_REQUEST);
    CHECK(
      std::get<resident_errort>(s->check(request, messages)).kind ==
      kind::BAD_REQUEST);
  }
  else
  {
    auto &p = std::get<resident_modelt>(model).properties.properties;
    REQUIRE(p.size() == 2);
    CHECK(p.back().is_assumption());
    CHECK(p.back().is_unsupported());
    auto dropped =
      std::get<resident_check_resultt>(s->check(request, messages));
    REQUIRE(dropped.properties.size() == 2);
    CHECK(dropped.properties[0].status == status::INCONCLUSIVE);
    CHECK_FALSE(dropped.properties[0].witness_trace.has_value());
    CHECK(dropped.properties[1].status == status::UNSUPPORTED);
  }
  request.inject.clear();
  auto clean = std::get<resident_check_resultt>(s->check(request, messages));
  REQUIRE(clean.properties.size() == 1);
  CHECK(clean.properties[0].status == status::REFUTED);
  CHECK(clean.properties[0].failing_frame == 1);
}

TEST_CASE("Resident injection adds monitor state", "[ebmc][resident]")
{
  register_language(new_verilog_language);
  format_hooks();
  using status = resident_propertyt::statust;
  temporary_filet fixture{"monitor", ".sv"};
  std::ofstream(fixture()) << R"(
module leaf(input wire clk, input bit d, output bit q);
  bit hold;
  always_ff @(posedge clk) begin hold <= d; q <= hold; end
endmodule
module mid(input wire clk, input bit d, output bit q);
  leaf u(clk, d, q);
endmodule
module main(input wire clk, input bit d);
  localparam bit [1:0] LIMIT = 2;
  bit q;
  bit [1:0] n = 0;
  mid m(clk, d, q);
  always_ff @(posedge clk) if(d) n <= n + 1;
  low: assert property (@(posedge clk) n != 3);
endmodule
)";
  null_message_handlert messages;
  resident_open_optionst options;
  options.live = GENERATE(false, true);
  options.files = {fixture()};
  const auto mode = GENERATE("slang", "slang-strict");
  auto opened = resident_sessiont::open(options, messages, mode);
  auto &s = std::get<std::unique_ptr<resident_sessiont>>(opened);
  resident_check_requestt request;
  request.bound = 6;
  const auto check = [&](std::string item)
  {
    request.inject = {{"main", std::move(item)}};
    return s->check(request, messages);
  };
  // A saturating counter of the frozen input bounds the frozen counter.
  const std::string count =
    "bit [1:0] seen = 0;\n"
    "always_ff @(posedge clk) if(d && seen != LIMIT) seen <= seen + 1;\n"
    "wire full = seen == LIMIT;\n";
  auto capped = std::get<resident_check_resultt>(
    check(count + "cap: assume property (@(posedge clk) !(full && d));"));
  REQUIRE(capped.properties.size() == 2);
  CHECK(capped.properties[0].status == status::PROVED_WITH_BOUND);
  CHECK(capped.properties[1].name == "main.cap");
  CHECK(capped.properties[1].status == status::ASSUMED);
  auto model = std::get<resident_modelt>(s->model(request, messages));
  CHECK(model.model.symbol_table.has_symbol("Verilog::$root.main.seen"));
  CHECK(model.model.symbol_table.has_symbol("Verilog::$root.main.full"));
  // The state alone restricts nothing.
  auto free = std::get<resident_check_resultt>(
    check(count + "seen_low: assert property (@(posedge clk) seen != 3);"));
  REQUIRE(free.properties.size() == 2);
  CHECK(free.properties[0].status == status::REFUTED);
  CHECK(free.properties[1].status == status::PROVED_WITH_BOUND);
  // A register samples a signal two instances below, as the design does.
  const std::string echo =
    "bit was;\nalways @(posedge clk) was <= m.u.hold;\n"
    "echo: assert property (@(posedge clk) ##1 was ";
  auto same =
    std::get<resident_check_resultt>(check(echo + "== q);"));
  REQUIRE(same.properties.size() == 2);
  CHECK(same.properties[1].status == status::PROVED_WITH_BOUND);
  auto differs =
    std::get<resident_check_resultt>(check(echo + "!= q);"));
  CHECK(differs.properties[1].status == status::REFUTED);

  const std::string tail = " x: assume property (@(posedge clk) d);";
  for(const auto &[item, reason] :
      std::vector<std::pair<std::string, std::string>>{
        {"always_ff @(posedge clk) n <= 0;", "assign only what it declares"},
        {"assign q = 0;", "assign only what it declares"},
        {"always @(posedge clk) m.u.hold <= 0;",
         "assign only what it declares"},
        {"bit s; always @(posedge clk) begin s <= d; n[0] <= s; end",
         "assign only what it declares"},
        {"bit s; always @(posedge clk) s <= (n = 0);",
         "unsupported injected expression"},
        {"wire w = q; assign w = 0;", "constraint is not a definition"},
        {"wire w;", "no single driver"},
        {"bit n = 0;", "injected signal already declared: n"},
        {"always @(posedge clk) begin bit n; n = d; end",
         "local declaration in injected block"},
        {"bit s = 0; always @(posedge d) s <= 1;",
         "conflicting injection clock"},
        {"bit s = d;", "nonconstant initializer in injected state"},
        {"bit s; always @(posedge clk) s <= $past(d);",
         "system call in injected state"},
        {"leaf extra(clk, d, q);", "unsupported injected item"},
        {"initial n = 0;", "unsupported injected item"}})
  {
    CAPTURE(item);
    const auto refused = std::get<resident_errort>(check(item + tail));
    CHECK(refused.kind == resident_errort::kindt::BAD_REQUEST);
    CHECK(refused.message.find(reason) != std::string::npos);
    CHECK(
      std::holds_alternative<resident_errort>(s->model(request, messages)));
  }
  request.inject.clear();
  auto clean = std::get<resident_check_resultt>(s->check(request, messages));
  REQUIRE(clean.properties.size() == 1);
  CHECK(clean.properties[0].status == status::REFUTED);
}

TEST_CASE(
  "Resident injection sees the observable async-reset value",
  "[ebmc][resident]")
{
  register_language(new_verilog_language);
  format_hooks();
  temporary_filet fixture{"async-reset", ".sv"};
  std::ofstream(fixture()) << R"(
module main(input clk, rst, d, other);
  reg q;
  always_ff @(posedge clk or posedge rst) if(rst) q <= 0; else q <= d;
  p: assert property(@(posedge clk) q |-> d);
endmodule
)";
  null_message_handlert messages;
  resident_open_optionst options;
  options.files = {fixture()};
  const auto mode = GENERATE("slang", "slang-strict");
  auto opened = resident_sessiont::open(options, messages, mode);
  auto &s = std::get<std::unique_ptr<resident_sessiont>>(opened);
  resident_check_requestt request;
  request.bound = 2;
  request.inject = {
    {"main", "x: assert property (@(posedge clk) rst |-> !q);"}};
  const auto checked =
    std::get<resident_check_resultt>(s->check(request, messages));
  REQUIRE(checked.properties.size() == 2);
  CHECK(
    checked.properties.back().status ==
    resident_propertyt::statust::PROVED_WITH_BOUND);
  request.inject = {
    {"main", "x: assert property (@(posedge other) rst |-> !q);"}};
  const auto refused = std::get<resident_errort>(s->check(request, messages));
  CHECK(refused.kind == resident_errort::kindt::BAD_REQUEST);
  CHECK(
    refused.message.find("conflicting injection clock") != std::string::npos);
}

TEST_CASE(
  "Resident injection respects omitted default disables",
  "[ebmc][resident]")
{
  register_language(new_verilog_language);
  format_hooks();
  temporary_filet fixture{"default-disable", ".sv"};
  std::ofstream(fixture()) << R"(
module main(input wire clk, d);
  bit rst = 1;
  always_ff @(posedge clk) rst <= 0;
  default disable iff (rst);
endmodule
)";
  null_message_handlert messages;
  resident_open_optionst options;
  options.files = {fixture()};
  auto opened = resident_sessiont::open(options, messages, "slang");
  auto &s = std::get<std::unique_ptr<resident_sessiont>>(opened);
  resident_check_requestt request;
  request.inject = {{"main", "a: assume property (@(posedge clk) d);"}};
  auto inherited = s->model(request, messages);
  REQUIRE(
    std::get<resident_errort>(inherited).kind ==
    resident_errort::kindt::BAD_REQUEST);
  request.inject = {
    {"main", "a: assume property (@(posedge clk) disable iff (0) d);"}};
  auto model = s->model(request, messages);
  auto &p = std::get<resident_modelt>(model).properties.properties;
  REQUIRE(p.size() == 1);
  CHECK(p.front().status == resident_propertyt::statust::ASSUMED);
}

TEST_CASE(
  "Resident injection is refused after an unclocked fallback",
  "[ebmc][resident]")
{
  register_language(new_verilog_language);
  format_hooks();
  temporary_filet fixture{"unclocked-resident", ".sv"};
  std::ofstream(fixture()) << R"(
module main(input wire clk, input bit a);
  bit d1 = 0, d2 = 0;
  always_ff @(posedge clk) begin d1 <= a; d2 <= d1; end
  property follows; d1 |=> d2; endproperty
  p: assert property (follows);
endmodule
)";
  null_message_handlert messages;
  resident_open_optionst options;
  options.files = {fixture()};
  auto opened = resident_sessiont::open(options, messages, "slang");
  REQUIRE(std::holds_alternative<std::unique_ptr<resident_sessiont>>(opened));
  auto &s = std::get<std::unique_ptr<resident_sessiont>>(opened);
  resident_check_requestt request;
  request.bound = 2;
  request.inject = {{"main", "q: assert property (@(posedge clk) a || !a);"}};
  const auto refused = std::get<resident_errort>(s->check(request, messages));
  CHECK(refused.kind == resident_errort::kindt::BAD_REQUEST);
  CHECK(
    refused.message.find("design required whole-design native fallback") !=
    std::string::npos);
  request.inject.clear();
  auto clean = std::get<resident_check_resultt>(s->check(request, messages));
  REQUIRE(clean.properties.size() == 1);
  CHECK(clean.properties[0].name == "main.p");
  CHECK(
    clean.properties[0].status ==
    resident_propertyt::statust::PROVED_WITH_BOUND);
}

TEST_CASE("Runtime power expansion is bounded", "[ebmc][verilog]")
{
  require_lowering_gap(
    R"(
module main(input bit [7:0] a, input bit [8:0] e);
  wire [7:0] y = a ** e;
endmodule
)",
    "power exponent wider than eight magnitude bits");
  require_lowering_gap(
    R"(
module main(input bit [7:0] a);
  wire [7:0] y = a ** 256;
endmodule
)",
    "power exponent above 255");
}

TEST_CASE("A signedness cast needs a two-state operand", "[ebmc][verilog]")
{
  require_lowering_gap(
    R"(
module main;
  wire signed [3:0] y = $signed(4'b1x01);
endmodule
)",
    "four-state signedness cast");
  require_lowering_gap(
    R"(
module main(input bit [3:0] a);
  wire [2:0] y = $countbits(a, 1'b1);
endmodule
)",
    "system or method call");
}

TEST_CASE("Property-local lowering never widens the design", "[ebmc][verilog]")
{
  // p keeps its property-local gap. A power, a zero replication or a
  // signedness cast lowered in another property or in a default disable must
  // not retry the design.
  const std::string use = GENERATE(
    "(v ** 2) == 8'd1", "{{0{v}}, v} == 8'd1", "$signed(v) < 0");
  const bool in_property = GENERATE(true, false);
  const bool use_first = GENERATE(true, false);
  CAPTURE(use, in_property, use_first);
  const std::string q = in_property
                          ? "q: assert property (@(posedge clk) " + use + ");\n"
                          : "default disable iff (" + use + ");\n";
  const std::string p =
    "p: assert property (@(posedge clk) a |-> ((a ##[1:2] b and a) #-# d));\n";
  temporary_filet file{"local-widen", ".sv"};
  const auto path = file();
  std::ofstream(path)
    << "module main(input wire clk, a, b, d, input bit [7:0] v);\n"
    << (use_first ? q + p : p + q)
    << "keep: assert property (@(posedge clk) a || !a);\nendmodule\n";
  const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
  null_message_handlert messages;
  const auto model = slang_elaborate(cmdline, messages);
  REQUIRE(model.has_value());
  const auto &symbols = model->symbol_table;
  // Under the default disable, p inherits it and the disable check comes first.
  CHECK(
    symbols.lookup_ref("Verilog::$root.main.p").type.get("#slang_unsupported") ==
    (in_property ? "followed-by" : "variable completion under disable iff"));
  // keep lowers, so a default disable was not rejected either.
  CHECK(symbols.lookup_ref("Verilog::$root.main.keep")
          .type.get("#slang_unsupported")
          .empty());
  if(in_property)
    CHECK(symbols.lookup_ref("Verilog::$root.main.q")
            .type.get("#slang_unsupported")
            .empty());
}

TEST_CASE("A reset names one input and its first level", "[ebmc][verilog]")
{
  // high and low need the reset to disable their first attempt. deep reads
  // two ticks back, and never has it.
  struct caset
  {
    const char *option, *announced;
    bool high, low;
  };
  const auto c = GENERATE(
    caset{nullptr, "", false, false},
    caset{"main.rst", "", true, false},
    caset{"!main.rst_n", "", false, true},
    caset{" ~ main.rst_n ", "", false, true},
    caset{nullptr, "main.rst", true, false},
    caset{nullptr, "!main.rst_n", false, true},
    // The option is the reset of the model.
    caset{"main.rst", "!main.rst_n", true, false},
    caset{"main.d[0]", "main.rst", false, false},
    // Neither level, another module, a vector, or no input.
    caset{"!main.rst", "", false, false},
    caset{"main.rst_n", "", false, false},
    caset{"rst", "", false, false},
    caset{"other.rst", "", false, false},
    caset{"main.rst == 1", "", false, false},
    caset{"main.wide", "", false, false},
    caset{"main.q1", "", false, false});
  CAPTURE(c.option, c.announced);
  temporary_filet file{"reset-mask", ".sv"};
  const auto path = file();
  std::ofstream(path) << R"(
module main(input logic clk, rst, rst_n, input logic [1:0] wide, d);
  logic [1:0] q1, q2;
  always_ff @(posedge clk) begin q1 <= d; q2 <= q1; end
  default clocking @(posedge clk); endclocking
  high: assert property (disable iff (rst || wide[0]) $past(q1) == q2);
  low: assert property (disable iff (!rst_n) $stable(q1) == (q1 == q2));
  deep: assert property (disable iff (rst || !rst_n) $past(q1, 2) == $past(q2));
endmodule
)";
  std::vector<const char *> argv = {
    "ebmc", "--frontend", "slang", path.c_str()};
  if(c.option)
    argv.insert(argv.end(), {"--reset", c.option});
  cmdlinet cmdline;
  REQUIRE_FALSE(
    cmdline.parse(int(argv.size()), argv.data(), "(frontend):(reset):"));
  null_message_handlert messages;
  slang_initial_reset(c.announced);
  const auto model = slang_elaborate(cmdline, messages);
  slang_initial_reset("");
  REQUIRE(model.has_value());
  const auto gap = [&](const std::string &name)
  {
    const auto &symbol =
      model->symbol_table.lookup_ref("Verilog::$root.main." + name);
    return id2string(symbol.type.get("#slang_unsupported"));
  };
  const std::string cold = "non-two-state sample";
  CHECK(gap("high") == (c.high ? "" : cold));
  CHECK(gap("low") == (c.low ? "" : cold));
  CHECK(gap("deep") == cold);
}

TEST_CASE("A zero replication keeps its operand's effects", "[ebmc][verilog]")
{
  const std::string effect = R"(
module main(input bit clk, input bit [3:0] d);
  bit [3:0] q;
  int x;
  always_ff @(posedge clk) q <= {{0{x++}}, d};
endmodule
)";
  require_lowering_gap(effect, "side effect in a zero replication");
  // Control: the pure operand still lowers.
  auto pure = effect;
  pure.replace(pure.find("x++"), 3, "x");
  temporary_filet fixture{"zero-pure", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << pure;
  const char *argv[] = {"ebmc", "--frontend", "slang-strict", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
  std::ostringstream output;
  stream_message_handlert messages{output};
  CHECK(slang_elaborate(cmdline, messages).has_value());
}

static void require_property_gap(
  const std::string &source,
  const std::string &prop,
  const char *reason,
  bool two_clocks = false)
{
  temporary_filet fixture{"prop-gap", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << source;
  for(const auto *frontend : {"slang", "slang-strict"})
  {
    CAPTURE(frontend, prop, reason);
    const char *argv[] = {"ebmc", "--frontend", frontend, path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):(slang-clock-mode):"));
    cmdline.set("slang-clock-mode", "single");
    std::ostringstream output;
    stream_message_handlert messages{output};
    if(two_clocks && cmdline.get_value("frontend") == "slang")
      require_clock_error(cmdline, "non-single-clock posedge");
    else if(cmdline.get_value("frontend") == "slang")
    {
      const auto model = slang_elaborate(cmdline, messages);
      REQUIRE(model.has_value());
      CHECK(
        model->symbol_table.lookup_ref("Verilog::$root.main." + prop)
          .type.get("#slang_unsupported") == reason);
    }
    else
    {
      try
      {
        slang_elaborate(cmdline, messages);
        FAIL("Strict mode must reject the unsupported property");
      }
      catch(const ebmc_errort &error)
      {
        CHECK(error.exit_code() == 2);
        CHECK(error.what().find(reason) != std::string::npos);
      }
    }
  }
}

TEST_CASE(
  "Named property clocking and ranged-delay temporal guards stay enforced",
  "[ebmc][verilog]")
{
  // Ranged delays with iff still trigger the compound-sequence guard.
  require_property_gap(
    R"(
module main(input bit clk, a, b);
  p: assert property (@(posedge clk) (##[1:2] a) |-> (b iff s_nexttime !b));
endmodule
)",
    "p",
    "temporal expansion with compound sequence");
  // Parenthesized clocks in named properties still enforce clock checks.
  require_property_gap(
    R"(
module main(input bit clk1, clk2, a);
  property p; (@(posedge clk1) a); endproperty
  c: assert property (@(posedge clk2) p);
endmodule
)",
    "c",
    "conflicting named assertion clock",
    true);
  require_property_gap(
    R"(
module main(input bit clk1, clk2, a, b);
  property p; @(posedge clk1) a |-> (@(posedge clk2) b); endproperty
  c: assert property (p);
endmodule
)",
    "c",
    "property Assert",
    true);
}

TEST_CASE("Parameter literal spelling drops across conversions", "[ebmc][verilog]")
{
  temporary_filet fixture{"param-spelling", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << R"(
typedef enum logic [3:0] { LA = 4'hA } el_t;
module child #(
  parameter bit [3:0] PB = 8'hAB,
  parameter bit [7:0] P8 = 8'hAB,
  parameter PU = 8'hAB
) (input bit clk, output bit [7:0] o);
  assign o = PB + P8 + PU;
endmodule
module main #(
  parameter int P = 1
) (input bit clk, output bit [7:0] o);
  function automatic bit [7:0] f();
    return 8'hAB;
  endfunction
  localparam bit [7:0] S = 8'hAB;
  localparam bit [3:0] V = S;
  localparam bit [7:0] W = S;
  localparam bit signed [7:0] T = S;
  localparam bit [11:0] WID = S;
  localparam logic [7:0] L = S;
  localparam bit [3:0] VP = P;
  localparam bit [31:0] B32 = P;
  localparam int IP = P;
  localparam integer JP = P;
  localparam bit [3:0] DIR_NARROW = 8'hAB;
  localparam bit [3:0] DIR_DEC = 1;
  localparam bit [7:0] C1 = S;
  localparam bit [3:0] C2 = C1;
  localparam bit [7:0] C3 = C2;
  localparam U_NONE = 8'hAB;
  localparam [7:0] U_RANGE = 8'hAB;
  localparam U5 = 5;
  localparam integer I5 = 5;
  localparam int N5 = 5;
  localparam el_t EL = LA;
  localparam bit [7:0] WIDE_LA = LA;
  localparam bit [3:0] F_NARROW = f();
  localparam bit [7:0] F_SAME = f();
  localparam logic [3:0] LN = 8'hxA;
  localparam bit [3:0] BN = 8'hxA;
  wire [7:0] o1, o2;
  child #(.PB(4'h5), .P8(S), .PU(4'h5)) c1(.clk(clk), .o(o1));
  child #(.PB(8'h35), .P8(4'h5), .PU(S)) c2(.clk(clk), .o(o2));
  assign o = o1 + o2 + W + T + L + C3 + U_NONE + U_RANGE + U5[7:0] + I5[7:0] +
             N5[7:0] + WIDE_LA + F_SAME + LN + BN;
endmodule
)";
  const char *argv[] = {
    "ebmc", "--frontend", "slang-strict", "--top", "main", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(6, argv, "(frontend):(top):"));
  std::ostringstream output;
  stream_message_handlert messages{output};
  const auto model = slang_elaborate(cmdline, messages);
  REQUIRE(model.has_value());
  const auto &symbols = model->symbol_table;
  auto spelling_of = [&](const std::string &name)
  {
    return id2string(
      symbols.lookup_ref("Verilog::$root.main." + name)
        .value.get("#verilog_value"));
  };
  auto value_of = [&](const std::string &name)
  {
    return id2string(
      symbols.lookup_ref("Verilog::$root.main." + name).value.get(ID_value));
  };
  // Same-type two-state parameters keep their literal spelling.
  CHECK(spelling_of("S") == "8'hAB");
  CHECK(spelling_of("W") == "8'hAB");
  CHECK(spelling_of("P") == "1");
  CHECK(spelling_of("IP") == "1");
  CHECK(spelling_of("C1") == "8'hAB");
  CHECK(spelling_of("U_NONE") == "8'hAB");
  CHECK(spelling_of("U5") == "5");
  CHECK(spelling_of("N5") == "5");
  CHECK(spelling_of("EL") == "4'hA");
  CHECK(spelling_of("F_SAME") == "8'hAB");
  CHECK(spelling_of("c1.PB") == "4'h5");
  CHECK(spelling_of("c1.P8") == "8'hAB");
  CHECK(spelling_of("c1.PU") == "4'h5");
  CHECK(spelling_of("c2.PU") == "8'hAB");
  // Conversions (width, sign, declared four-state) drop #verilog_value.
  CHECK(value_of("V") == "B");
  CHECK(spelling_of("V").empty());
  CHECK(spelling_of("T").empty());
  CHECK(spelling_of("WID").empty());
  CHECK(spelling_of("L").empty());
  CHECK(value_of("VP") == "1");
  CHECK(spelling_of("VP").empty());
  CHECK(spelling_of("B32").empty());
  CHECK(spelling_of("JP").empty());
  CHECK(value_of("DIR_NARROW") == "B");
  CHECK(spelling_of("DIR_NARROW").empty());
  CHECK(spelling_of("DIR_DEC").empty());
  CHECK(value_of("C2") == "B");
  CHECK(spelling_of("C2").empty());
  CHECK(value_of("C3") == "B");
  CHECK(spelling_of("C3").empty());
  CHECK(spelling_of("U_RANGE").empty());
  CHECK(spelling_of("I5").empty());
  CHECK(spelling_of("WIDE_LA").empty());
  CHECK(value_of("F_NARROW") == "B");
  CHECK(spelling_of("F_NARROW").empty());
  CHECK(value_of("LN") == "A");
  CHECK(spelling_of("LN").empty());
  CHECK(value_of("BN") == "A");
  CHECK(spelling_of("BN").empty());
  CHECK(spelling_of("c2.PB").empty());
  CHECK(spelling_of("c2.P8").empty());
  // The elements of an unpacked parameter cannot retain X or Z.
  require_lowering_gap(
    R"(
module main(input bit clk);
  localparam logic [7:0] LX [2] = '{8'b1x0z_0000, 8'd0};
endmodule
)",
    "X/Z literal");
}

TEST_CASE(
  "Nonconstant bit-select reads preserve widening and keep writes guarded",
  "[ebmc][verilog]")
{
  // In RTL alongside an unsupported property (cover of an implication), a
  // dynamic bit-select read still triggers whole-design retry so no native
  // verdict is lost.
  {
    temporary_filet file{"dyn-bitsel-widen", ".sv"};
    const auto path = file();
    std::ofstream(path) << R"(
module main(input wire clk, a, b, input bit [3:0] v, input bit [1:0] idx);
  wire y = v[idx];
  p: cover property (@(posedge clk) a |-> b);
  keep: assert property (@(posedge clk) y == v[idx]);
endmodule
)";
    const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    std::ostringstream output;
    stream_message_handlert messages{output};
    CHECK_FALSE(slang_elaborate(cmdline, messages).has_value());
    CHECK(
      output.str().find(
        "nonconstant bit select with an unsupported property CoverProperty") !=
      std::string::npos);
  }
  // Inside a property, a dynamic bit-select read does not widen the design.
  {
    temporary_filet file{"dyn-bitsel-local", ".sv"};
    const auto path = file();
    std::ofstream(path) << R"(
module main(input wire clk, a, b, d, input bit [3:0] v, input bit [1:0] idx);
  q: assert property (@(posedge clk) v[idx] == v[idx]);
  p: assert property (@(posedge clk) a |-> ((a ##[1:2] b and a) #-# d));
  keep: assert property (@(posedge clk) a || !a);
endmodule
)";
    const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    null_message_handlert messages;
    const auto model = slang_elaborate(cmdline, messages);
    REQUIRE(model.has_value());
    const auto &symbols = model->symbol_table;
    CHECK(
      symbols.lookup_ref("Verilog::$root.main.p")
        .type.get("#slang_unsupported") == "followed-by");
    CHECK(symbols.lookup_ref("Verilog::$root.main.q")
            .type.get("#slang_unsupported")
            .empty());
  }
  // Both kinds of procedural write reach the guarded RTL update.
  for(const auto *write :
      {"always_ff @(posedge clk) q[i] <= d;",
       "always_comb begin q = 0; q[i] = d; end"})
  {
    temporary_filet file{"dyn-write", ".sv"};
    const auto path = file();
    std::ofstream(path) << "module main(input bit clk, d, input bit [1:0] i,"
                           "output logic [3:0] q); "
                        << write << " endmodule\n";
    const char *argv[] = {"ebmc", "--frontend", "slang-strict", path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):"));
    null_message_handlert messages;
    CHECK(slang_elaborate(cmdline, messages).has_value());
  }
}

TEST_CASE(
  "Package-qualified enum base range uses evaluated bounds",
  "[ebmc][verilog]")
{
  temporary_filet fixture{"enum-pkg-range", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << R"(
package p;
  parameter int W = 6;
endpackage
parameter int UW = 6;

typedef enum logic [p::W-1:0] { UA = 6'h00, UC = 6'h2A } u_op_t;

module child #(parameter int K = 1) (input bit clk, output logic [7:0] o);
  typedef enum logic [p::W+K-1:0] { PA = 0, PB = 1 } p_t;
  p_t v;
  assign v = PB;
  assign o = v;
endmodule

module main #(parameter int MW = 6) (input bit clk, input bit d);
  typedef enum logic [p::W-1:0] { MA = 6'h00, MB = 6'h01 } m_op_t;
  typedef enum bit [0:p::W-1] { AA = 6'h02, AB = 6'h03 } asc_t;
  typedef enum logic signed [p::W-1:0] { SN = -6'sd2, SP = 6'sd2 } sgn_t;
  typedef enum logic [p::W+1:2] { OA = 6'h04, OB = 6'h05 } off_t;
  typedef enum logic [p::W-3:-2] { NA = 6'h06, NB = 6'h07 } neg_t;
  typedef enum logic [MW-1:0] { KA = 6'h00, KB = 6'h01 } mod_t;
  typedef enum logic [UW-1:0] { QA = 6'h00, QB = 6'h01 } unit_t;
  u_op_t u;
  m_op_t m;
  asc_t a;
  sgn_t s;
  off_t o;
  neg_t n;
  mod_t km;
  unit_t ku;
  wire [7:0] o1;
  wire [7:0] o2;
  child #(.K(1)) c1(.clk(clk), .o(o1));
  child #(.K(2)) c2(.clk(clk), .o(o2));
  assign u = d ? UC : UA;
  assign m = d ? MB : MA;
  assign a = d ? AB : AA;
  assign s = d ? SP : SN;
  assign o = d ? OB : OA;
  assign n = d ? NB : NA;
  assign km = d ? KB : KA;
  assign ku = d ? QB : QA;
endmodule
)";
  const char *argv[] = {
    "ebmc", "--frontend", "slang-strict", "--top", "main", path.c_str()};
  cmdlinet cmdline;
  REQUIRE_FALSE(cmdline.parse(6, argv, "(frontend):(top):"));
  std::ostringstream output;
  stream_message_handlert messages{output};
  const auto model = slang_elaborate(cmdline, messages);
  REQUIRE(model.has_value());
  const auto &symbols = model->symbol_table;

  auto parse_bound = [](const exprt &e) -> int64_t
  {
    if(e.id() == ID_unary_minus)
    {
      REQUIRE(e.operands().size() == 1);
      REQUIRE(e.operands()[0].id() == ID_constant);
      return -std::stoll(id2string(e.operands()[0].get(ID_value)));
    }
    REQUIRE(e.id() == ID_constant);
    return std::stoll(id2string(e.get(ID_value)));
  };

  auto check_evaluated = [&](
                           const std::string &typedef_id,
                           int64_t want_left,
                           int64_t want_right,
                           bool want_signed)
  {
    CAPTURE(typedef_id, want_left, want_right, want_signed);
    const auto &t = symbols.lookup_ref(typedef_id).type;
    REQUIRE(t.get(ID_C_verilog_type) == ID_verilog_enum);
    const auto width = to_bitvector_type(t).get_width();
    CHECK(t.id() == (want_signed ? ID_signedbv : ID_unsignedbv));
    const auto &enum_sym = symbols.lookup_ref(t.get(ID_C_identifier));
    const auto &raw_enum = to_verilog_enum_type(enum_sym.type);
    REQUIRE(raw_enum.base_type().id() == ID_verilog_packed_array);
    const auto &range =
      static_cast<const exprt &>(raw_enum.base_type().find(ID_range));
    REQUIRE(range.operands().size() == 2);
    const auto left = parse_bound(range.operands()[0]);
    const auto right = parse_bound(range.operands()[1]);
    CHECK(left == want_left);
    CHECK(right == want_right);
    CHECK(static_cast<std::size_t>(std::llabs(left - right) + 1) == width);
  };

  check_evaluated("Verilog::$unit::u_op_t", 5, 0, false);
  check_evaluated("Verilog::$root.main.m_op_t", 5, 0, false);
  check_evaluated("Verilog::$root.main.asc_t", 0, 5, false);
  check_evaluated("Verilog::$root.main.sgn_t", 5, 0, true);
  check_evaluated("Verilog::$root.main.off_t", 7, 2, false);
  check_evaluated("Verilog::$root.main.neg_t", 3, -2, false);
  check_evaluated("Verilog::$root.main.c1.p_t", 6, 0, false);
  check_evaluated("Verilog::$root.main.c2.p_t", 7, 0, false);

  CHECK(symbols.lookup_ref("Verilog::$unit::UC").value.get(ID_value) == "2A");
  CHECK(
    symbols.lookup_ref("Verilog::$root.main.c1.PB").value.get(ID_value) == "1");
  CHECK(
    symbols.lookup_ref("Verilog::$root.main.c2.PB").value.get(ID_value) == "1");

  // Accepted bases keep their written expressions rather than evaluated numbers.
  for(const char *id : {"Verilog::$root.main.mod_t", "Verilog::$root.main.unit_t"})
  {
    const auto &t = symbols.lookup_ref(id).type;
    const auto &raw_enum =
      to_verilog_enum_type(symbols.lookup_ref(t.get(ID_C_identifier)).type);
    const auto &range =
      static_cast<const exprt &>(raw_enum.base_type().find(ID_range));
    REQUIRE(range.operands().size() == 2);
    CHECK(range.operands()[0].id() == ID_minus);
  }

  // The package constant is shared. The evaluated ranges do not retain
  // unresolved package references.
  const auto &width = symbols.lookup_ref("Verilog::p::W");
  CHECK(width.is_macro);
  CHECK(width.value.get(ID_value) == "6");
  for(const auto &entry : symbols.symbols)
  {
    CHECK(entry.second.type.pretty().find("verilog_package_scope") ==
          std::string::npos);
    CHECK(entry.second.value.pretty().find("verilog_package_scope") ==
          std::string::npos);
  }

  // No-loss: an evaluated enum base next to an unsupported property falls back
  // whole in relaxed mode.
  {
    temporary_filet noloss{"enum-pkg-noloss", ".sv"};
    const auto nl_path = noloss();
    std::ofstream(nl_path) << R"(
package p; parameter int W = 6; endpackage
typedef enum logic [p::W-1:0] { UA = 6'h00, UB = 6'h01 } u_op_t;
module main(input bit clk, input bit d);
  u_op_t u;
  assign u = d ? UB : UA;
  p_enum: assert property (@(posedge clk) d ? (u == UB) : (u == UA));
  cover property (@(posedge clk) u == UB);
endmodule
)";
    const char *nl_argv[] = {
      "ebmc", "--frontend", "slang", "--top", "main", nl_path.c_str()};
    cmdlinet nl_cmd;
    REQUIRE_FALSE(nl_cmd.parse(6, nl_argv, "(frontend):(top):"));
    std::ostringstream nl_out;
    stream_message_handlert nl_msgs{nl_out};
    CHECK_FALSE(slang_elaborate(nl_cmd, nl_msgs).has_value());
    CHECK(
      nl_out.str().find(
        "enum declaration with an unsupported unlabeled cover property") !=
      std::string::npos);
  }

  // Property-local unregistered enum must not widen the design.
  for(const bool reversed : {false, true})
  {
    CAPTURE(reversed);
    temporary_filet prop_local{"enum-pkg-local", ".sv"};
    const auto pl_path = prop_local();
    const std::string used =
      "  p_bad: assert property (@(posedge clk) bad);\n";
    const std::string cover = "  cover property (@(posedge clk) a);\n";
    std::ofstream(pl_path)
      << "package p; parameter int W = 6; endpackage\n"
      << "module main(input bit clk, input bit a);\n"
      << "  property bad;\n"
      << "    struct packed { enum logic [p::W-1:0] { X = 6'h00, Y } f; } s;\n"
      << "    a |-> a;\n"
      << "  endproperty\n"
      << (reversed ? cover + used : used + cover)
      << "  p_ok: assert property (@(posedge clk) a || !a);\n"
      << "endmodule\n";
    const char *pl_argv[] = {
      "ebmc", "--frontend", "slang", "--top", "main", pl_path.c_str()};
    cmdlinet pl_cmd;
    REQUIRE_FALSE(pl_cmd.parse(6, pl_argv, "(frontend):(top):"));
    std::ostringstream pl_out;
    stream_message_handlert pl_msgs{pl_out};
    const auto pl_model = slang_elaborate(pl_cmd, pl_msgs);
    REQUIRE(pl_model.has_value());
    CHECK(pl_out.str().find("using --frontend ebmc") == std::string::npos);
    CHECK(pl_model->symbol_table.lookup_ref("Verilog::$root.main.p_ok")
            .type.get("#slang_unsupported")
            .empty());
    CHECK(
      pl_model->symbol_table.lookup_ref("Verilog::$root.main.p_bad")
        .type.get("#slang_unsupported") == "unregistered enum type");
    CHECK(
      pl_model->symbol_table.lookup_ref("Verilog::$root.main.cover.1")
        .type.get("#slang_unsupported") == "unlabeled cover property");
  }
}

TEST_CASE(
  "Top-level four-state inputs and shared-clock sampled calls enforce guards",
  "[ebmc][verilog]")
{
  const auto expect_strict_gap =
    [](const std::string &source, const std::string &needle)
  {
    temporary_filet file{"q5a-strict-gap", ".sv"};
    const auto path = file();
    std::ofstream(path) << source;
    const char *argv[] = {
      "ebmc", "--top", "main", "--frontend", "slang-strict", path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(
      cmdline.parse(6, argv, "(top):(frontend):(slang-clock-mode):"));
    cmdline.set("slang-clock-mode", "single");
    null_message_handlert messages;
    try
    {
      (void)slang_elaborate(cmdline, messages);
      FAIL("expected slang-strict gap: " << needle);
    }
    catch(const ebmc_errort &error)
    {
      CAPTURE(source, error.what());
      CHECK(error.exit_code() == 2);
      CHECK(error.what().find(needle) != std::string::npos);
    }
  };

  // Explicit casts follow their operand: admitted for a 2-state or top-input
  // operand, rejected for a child logic variable (even when cast to bit).
  {
    temporary_filet file{"q5a-cast-ok", ".sv"};
    const auto path = file();
    std::ofstream(path)
      << "module child(input bit clk, input bit [3:0] x);\n"
      << "  p: assert property (@(posedge clk) 1'b1 |=> "
      << "logic'(x[0]) == logic'(x[0]));\n"
      << "endmodule\n"
      << "module main(input logic clk, input bit [3:0] x, input logic a);\n"
      << "  child c(.clk(clk), .x(x));\n"
      << "  q: assert property (@(posedge clk) 1'b1 |=> "
      << "logic'(a) == logic'(a));\n"
      << "  r: assert property (@(posedge clk) 1'b1 |=> "
      << "!$isunknown(1'b0) && $countones(4'd3) == 2 && $onehot0(x));\n"
      << "endmodule\n";
    const char *argv[] = {
      "ebmc", "--top", "main", "--frontend", "slang-strict", path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
    null_message_handlert messages;
    CHECK(slang_elaborate(cmdline, messages).has_value());
  }
  for(const std::string cast_expr : {"logic'(s)", "bit'(s)"})
  {
    expect_strict_gap(
      "module child(input bit clk); logic s;\n"
      "  p: assert property (@(posedge clk) 1'b1 |=> " +
        cast_expr + " == " + cast_expr +
        ");\n"
        "endmodule\n"
        "module main(input bit clk); child c(.clk(clk)); endmodule\n",
      "slang frontend: property Assert not supported");
  }

  // Keep four-state operands of X-observing functions off the widened
  // hierarchy route, including literals with a four-state type.
  for(const std::string call :
      {"$isunknown(a)",
       "$isunknown(1'bx)",
       "$countbits(a, 1'b1)",
       "$countones(a)",
       "$countones(4'bx011)"})
  {
    expect_strict_gap(
      "module child(input bit clk); endmodule\n"
      "module main(input logic clk, input logic [3:0] a);\n"
      "  child c(.clk(clk));\n"
      "  p: assert property (@(posedge clk) 1'b1 |=> (a[0] || (" +
        call +
        " != 0)));\n"
        "endmodule\n",
      call == "$isunknown(a)"
        ? "slang frontend: four-state $isunknown argument not supported"
        : "slang frontend: property Assert not supported");
  }

  // Positive control: a dead-branch in-range constant select lowers on the
  // widened route, pinning that the rejections below come from the select.
  {
    temporary_filet file{"q5a-dead-sel-ok", ".sv"};
    const auto path = file();
    std::ofstream(path)
      << "module child(input bit clk); endmodule\n"
      << "module main(input logic clk, input logic [3:0] v);\n"
      << "  child c(.clk(clk));\n"
      << "  p: assert property (@(posedge clk) 1'b1 |=> "
      << "((1'b0 ? v[0] : v[0]) == (1'b0 ? v[0] : v[0])));\n"
      << "endmodule\n";
    const char *argv[] = {
      "ebmc", "--top", "main", "--frontend", "slang-strict", path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
    null_message_handlert messages;
    CHECK(slang_elaborate(cmdline, messages).has_value());
  }

  // Nonconstant and out-of-range selects on a four-state top input stay off
  // the multi-module route; constant out-of-range selects reach widened()'s
  // bounds guard only in dead branches (slang rejects live ones with -W*-oob).
  for(const std::string sel :
      {"v[idx]", "v[idx +: 2]", "(1'b0 ? v[7] : v[0])",
       "(1'b0 ? v[4:3] : v[1:0])", "(1'b0 ? v[3 +: 2] : v[1:0])"})
  {
    expect_strict_gap(
      "module child(input bit clk); endmodule\n"
      "module main(input logic clk, input logic [3:0] v,\n"
      "            input bit [1:0] idx);\n"
      "  child c(.clk(clk));\n"
      "  p: assert property (@(posedge clk) 1'b1 |=> (" +
        sel + " == " + sel +
        "));\n"
        "endmodule\n",
      "slang frontend: property Assert not supported");
  }

  // Coerced top input driven inside a child (relaxed mode) is removed from
  // top_inputs and stays off the widened route.
  {
    temporary_filet file{"q5a-child-coerce", ".sv"};
    const auto path = file();
    std::ofstream(path)
      << "module child(input wire clk, input wire p);\n"
      << "  assign p = 1'b0;\n"
      << "endmodule\n"
      << "module main(input wire clk, input wire a);\n"
      << "  child c(.clk(clk), .p(a));\n"
      << "  p: assert property (@(posedge clk) a |=> a);\n"
      << "endmodule\n";
    const char *argv[] = {
      "ebmc", "--top", "main", "--frontend", "slang", path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(6, argv, "(top):(frontend):"));
    null_message_handlert messages;
    const auto table = slang_elaborate(cmdline, messages);
    REQUIRE(table.has_value());
    const symbolt *prop = table->symbol_table.lookup("Verilog::$root.main.p");
    REQUIRE(prop != nullptr);
    CHECK(prop->type.get_string("#slang_unsupported") == "property Assert");
    auto lazy = find_typed_frontend("slang")->open_lazy(cmdline, messages);
    typed_frontend_queryt query;
    query.properties = {"main.p"};
    CHECK_FALSE(lazy->lower(query, messages, nullptr).abstract_model);
  }

  // Procedural $past remains rejected even under a shared clock.
  expect_strict_gap(
    "module child(input bit clk, input bit d, output bit q);\n"
    "  always_ff @(posedge clk) q <= $past(d, 1);\n"
    "endmodule\n"
    "module main(input bit clk, input bit d); bit q;\n"
    "  child c(.clk(clk), .d(d), .q(q));\n"
    "endmodule\n",
    "slang frontend: system or method call not supported");

  expect_strict_gap(
    "module main(input logic clk, d);\n"
    "  property p; logic cap; @(posedge clk) (1, cap = d) |=> p; endproperty\n"
    "  a: assert property (p);\n"
    "endmodule\n",
    "slang frontend: recursive or forward named assertion not supported");

  expect_strict_gap(
    "module main(input logic clk, d, output logic q);\n"
    "  always_ff @(posedge clk) q <= d;\n"
    "  property p; logic cap; @(posedge clk) disable iff (q)\n"
    "    (1, cap = d) |=> cap == q; endproperty\n"
    "  a: assert property (p);\n"
    "endmodule\n",
    "slang frontend: state-dependent disable iff not supported");

  // Named-property clock gate runs before sampled_call.
  expect_strict_gap(
    "module child(input bit clk, input bit clk2, input bit d);\n"
    "  property p; @(posedge clk2) 1'b1 |=> $past(d, 1) == d; endproperty\n"
    "  a: assert property (@(posedge clk) p);\n"
    "endmodule\n"
    "module main(input bit clk, input bit clk2, input bit d);\n"
    "  child c(.clk(clk), .clk2(clk2), .d(d));\n"
    "endmodule\n",
    "slang frontend: conflicting named assertion clock not supported");
}

TEST_CASE(
  "Relaxed mode falls back on enum value out-of-range or overflow",
  "[ebmc][verilog]")
{
  const std::string body = GENERATE(
    "typedef enum logic [5:0] { A = 7'h7F } e_t;",
    "typedef enum logic [5:0] { A = 64 } e_t;",
    "typedef enum logic [5:0] { A = 6'h3F, B } e_t;");
  CAPTURE(body);
  temporary_filet fixture{"enum-range-fb", ".sv"};
  const auto path = fixture();
  std::ofstream(path)
    << "module main(input bit clk);\n  " << body << "\n"
    << "  e_t x;\n  assign x = A;\n"
    << "  p: assert property (@(posedge clk) x == A);\nendmodule\n";
  // Strict mode keeps the IEEE 6.19 error fatal.
  {
    const char *argv[] = {
      "ebmc", "--frontend", "slang-strict", "--top", "main", path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(6, argv, "(frontend):(top):"));
    null_message_handlert quiet;
    try
    {
      slang_elaborate(cmdline, quiet);
      FAIL("strict accepted enum out-of-range or overflow");
    }
    catch(const ebmc_errort &error)
    {
      CHECK(error.exit_code() == 2);
    }
  }
  // Relaxed mode falls back whole to native.
  {
    const char *argv[] = {
      "ebmc", "--frontend", "slang", "--top", "main", path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(6, argv, "(frontend):(top):"));
    std::ostringstream output;
    stream_message_handlert messages{output};
    CHECK_FALSE(slang_elaborate(cmdline, messages).has_value());
    CHECK(
      output.str().find(
        "enum value out of range or overflow "
        "(EnumValueOutOfRange/EnumValueOverflow); "
        "using --frontend ebmc for this design") != std::string::npos);
  }
  // A fitting narrower literal (5'h01 in logic [5:0]) is rejected in strict
  // mode and by native (6.19), and lowered directly in relaxed mode.
  {
    temporary_filet narrow{"enum-narrow-fit", ".sv"};
    const auto n_path = narrow();
    std::ofstream(n_path)
      << "module main(input bit clk);\n"
      << "  typedef enum logic [5:0] { A = 5'h01 } e_t;\n"
      << "  e_t x;\n  assign x = A;\n"
      << "  p: assert property (@(posedge clk) x == 6'h01);\nendmodule\n";
    {
      const char *argv[] = {
        "ebmc", "--frontend", "slang-strict", "--top", "main", n_path.c_str()};
      cmdlinet cmdline;
      REQUIRE_FALSE(cmdline.parse(6, argv, "(frontend):(top):"));
      null_message_handlert quiet;
      try
      {
        slang_elaborate(cmdline, quiet);
        FAIL("strict accepted narrower enum literal");
      }
      catch(const ebmc_errort &error)
      {
        CHECK(error.exit_code() == 2);
      }
    }
    const char *slang_argv[] = {
      "ebmc", "--frontend", "slang", "--top", "main", n_path.c_str()};
    cmdlinet slang_cmd;
    REQUIRE_FALSE(slang_cmd.parse(6, slang_argv, "(frontend):(top):"));
    std::ostringstream slang_out;
    stream_message_handlert slang_msgs{slang_out};
    const auto model = slang_elaborate(slang_cmd, slang_msgs);
    REQUIRE(model.has_value());
    CHECK(slang_out.str().find("using --frontend ebmc") == std::string::npos);

    const char *native_argv[] = {
      "ebmc", "--frontend", "ebmc", "--top", "main", n_path.c_str()};
    cmdlinet native_cmd;
    REQUIRE_FALSE(native_cmd.parse(6, native_argv, "(frontend):(top):"));
    null_message_handlert quiet;
    verilog_ebmc_languaget native_lang{native_cmd, quiet};
    CHECK_THROWS(native_lang.transition_system());

    const auto &s_sym = model->symbol_table.lookup_ref("Verilog::$root.main.A");
    CHECK(to_unsignedbv_type(s_sym.type).get_width() == 6);
    CHECK(to_constant_expr(s_sym.value).get_value() == "1");
  }
  // Mixed with a non-eligible error, relaxed mode stays fatal.
  {
    temporary_filet dup{"enum-range-dup", ".sv"};
    const auto dup_path = dup();
    std::ofstream(dup_path)
      << "module main(input bit clk);\n"
      << "  typedef enum logic [5:0] { A = 7'h7F, X = 6'h01, Y = 6'h01 } e_t;\n"
      << "  e_t v;\n  assign v = A;\nendmodule\n";
    const char *argv[] = {
      "ebmc", "--frontend", "slang", "--top", "main", dup_path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(6, argv, "(frontend):(top):"));
    null_message_handlert quiet;
    try
    {
      slang_elaborate(cmdline, quiet);
      FAIL("relaxed fell back despite duplicate enum value error");
    }
    catch(const ebmc_errort &error)
    {
      CHECK(error.exit_code() == 2);
    }
  }
  // Retry safety: followed-by on retry still stays rejected.
  {
    temporary_filet retry{"enum-range-retry", ".sv"};
    const auto r_path = retry();
    std::ofstream(r_path)
      << "module main(input bit clk, a, b, d);\n"
      << "  typedef enum logic [5:0] { A = 7'h7F } e_t;\n"
      << "  e_t v;\n  assign v = A;\n"
      << "  p: assert property (@(posedge clk) a |-> ((a ##[1:2] b) #-# d));\n"
      << "endmodule\n";
    const char *argv[] = {
      "ebmc", "--frontend", "slang", "--top", "main", r_path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(6, argv, "(frontend):(top):"));
    null_message_handlert quiet;
    try
    {
      slang_elaborate(cmdline, quiet);
      FAIL("relaxed retried despite followed-by");
    }
    catch(const ebmc_errort &error)
    {
      CHECK(error.exit_code() == 2);
      CHECK(error.what().find("followed-by on retry") != std::string::npos);
    }
  }
}
#include <ebmc/build_transition_system.h>

TEST_CASE("Module-level non-aggregate typedefs match native", "[ebmc][verilog]")
{
  register_language(new_verilog_language);
  format_hooks();

  const auto strip_locations = [](auto &self, irept &node) -> void
  {
    node.remove(ID_C_source_location);
    for(auto &sub : node.get_sub())
      self(self, sub);
    for(auto &named : node.get_named_sub())
      self(self, named.second);
  };

  // Parity: compare slang-lowered typedef symbols (width, signedness, packing,
  // ranges, attributes) directly against native elaboration across scalar,
  // vector, signed, predefined, packed/unpacked array, chained, shadowed,
  // generate-scoped, genvar-ranged, and non-ANSI port aliases.
  {
    temporary_filet fixture{"module-typedef-parity", ".sv"};
    const auto path = fixture();
    std::ofstream(path) << R"(
package types_pkg;
  typedef logic [7:0] word_t;
endpackage
typedef logic [3:0] shad_t;

module child #(parameter int W = 8) (a, b, c, o);
  typedef logic [7:0] cbyte_t;
  typedef cbyte_t calias_t;
  typedef calias_t calias2_t;
  typedef logic [W-1:0] cw_t;
  input cbyte_t a;
  input calias2_t b;
  input cw_t c;
  output logic [7:0] o;
  assign o = a ^ b ^ c;
endmodule

module main #(parameter type T = logic [7:0])
  (input bit clk, input T x, output logic [7:0] y);
  typedef types_pkg::word_t byte_t;
  typedef byte_t alias2_t;
  typedef bit signed [7:0] sbyte_t;
  typedef T shad_t;
  typedef byte_t [1:0] pair_t;
  typedef logic [7:0] mem_t [0:1];
  typedef int myint_t;
  typedef byte mybyte_t;
  typedef logic flag_t;
  typedef bit bflag_t;
  typedef logic [1:0] w_t;

  byte_t v = 8'h00;
  alias2_t v2 = 8'h00;
  sbyte_t sv = 8'sh00;
  shad_t sh = 8'h00;
  pair_t pr = 16'h0000;
  mem_t m;
  myint_t mi = 0;
  mybyte_t mb = 0;
  flag_t fl = 1'b0;
  bflag_t bf = 1'b0;
  w_t ov = 2'd0;

  child #(.W(8)) u(.a(x), .b(x), .c(x), .o(y));

  if(1) begin : g
    typedef logic [5:0] w_t;
    w_t iv = 6'd0;
    always @(posedge clk) iv <= x[5:0];
  end

  for(genvar i = 0; i < 2; ++i) begin : gi
    typedef logic [i+3:0] w_t;
    w_t lv = '0;
    always @(posedge clk) lv <= x[i+3:0];
  end

  always @(posedge clk) begin
    v <= byte_t'(x);
    v2 <= x;
    sv <= sbyte_t'(x);
    sh <= x;
    pr <= {x, x};
    m[0] <= x;
    m[1] <= x;
    mi <= 32'd1;
    mb <= 8'd2;
    fl <= x[0];
    bf <= x[1];
    ov <= x[1:0];
  end
  p: assert property (@(posedge clk) y == y);
endmodule
)";
    const char *slang_argv[] = {
      "ebmc", "--frontend", "slang-strict", "--top", "main", path.c_str()};
    cmdlinet slang_cmd;
    REQUIRE_FALSE(slang_cmd.parse(6, slang_argv, "(frontend):(top):"));
    std::ostringstream slang_out;
    stream_message_handlert slang_msg{slang_out};
    const auto slang_model = slang_elaborate(slang_cmd, slang_msg);
    REQUIRE(slang_model.has_value());

    const char *native_argv[] = {
      "ebmc", "--frontend", "ebmc", "--top", "main", path.c_str()};
    cmdlinet native_cmd;
    REQUIRE_FALSE(native_cmd.parse(6, native_argv, "(frontend):(top):"));
    std::ostringstream native_out;
    stream_message_handlert native_msg{native_out};
    verilog_ebmc_languaget native_lang{native_cmd, native_msg};
    const auto native_ts = native_lang.transition_system();
    REQUIRE(native_ts.has_value());

    for(const std::string name : {
          "Verilog::$unit::shad_t",
          "Verilog::$root.main.byte_t",
          "Verilog::$root.main.alias2_t",
          "Verilog::$root.main.sbyte_t",
          "Verilog::$root.main.shad_t",
          "Verilog::$root.main.pair_t",
          "Verilog::$root.main.mem_t",
          "Verilog::$root.main.myint_t",
          "Verilog::$root.main.mybyte_t",
          "Verilog::$root.main.flag_t",
          "Verilog::$root.main.bflag_t",
          "Verilog::$root.main.w_t",
          "Verilog::$root.main.u.cbyte_t",
          "Verilog::$root.main.u.calias_t",
          "Verilog::$root.main.u.calias2_t",
          "Verilog::$root.main.u.b",
          "Verilog::$root.main.u.cw_t",
          "Verilog::$root.main.g.w_t",
          "Verilog::$root.main.gi[0].w_t",
          "Verilog::$root.main.gi[1].w_t"})
    {
      CAPTURE(name);
      const auto *s_sym = slang_model->symbol_table.lookup(name);
      const auto *n_sym = native_ts->symbol_table.lookup(name);
      REQUIRE(s_sym != nullptr);
      REQUIRE(n_sym != nullptr);
      CHECK(s_sym->is_type == n_sym->is_type);
      CHECK(s_sym->is_macro == n_sym->is_macro);
      // The type checker keeps the four-valued types, and the name of the
      // type of one-bit vectors.
      auto s_type = make_two_valued(s_sym->type);
      auto n_type = make_two_valued(n_sym->type);
      if(n_type.id() == ID_bool)
      {
        s_type.remove(ID_C_verilog_type);
        n_type.remove(ID_C_verilog_type);
      }
      strip_locations(strip_locations, s_type);
      strip_locations(strip_locations, n_type);
      CHECK(s_type == n_type);
    }
  }

  // No-loss fallback: a non-aggregate module typedef next to an unsupported
  // property (unlabeled cover) still falls back whole in relaxed mode.
  {
    temporary_filet fixture{"module-typedef-noloss", ".sv"};
    const auto path = fixture();
    std::ofstream(path) << R"(
module main(input bit clk, input logic [7:0] x);
  typedef logic [7:0] byte_t;
  byte_t v = 8'h00;
  always @(posedge clk) v <= x;
  p_ok: assert property (@(posedge clk) v == v);
  cover property (@(posedge clk) v == x);
endmodule
)";
    const char *argv[] = {"ebmc", "--frontend", "slang", "--top", "main", path.c_str()};
    cmdlinet cmd;
    REQUIRE_FALSE(cmd.parse(6, argv, "(frontend):(top):"));
    std::ostringstream out;
    stream_message_handlert msg{out};
    const auto model = slang_elaborate(cmd, msg);
    CHECK_FALSE(model.has_value());
    CHECK(out.str().find("using --frontend ebmc") != std::string::npos);
  }

  // Both aliases must denote the completed record, including when the
  // referenced variable precedes the full definition.
  {
    temporary_filet fixture{"typedef-completion", ".sv"};
    const auto path = fixture();
    std::ofstream(path) << R"(
module main;
  typedef struct s_t;
  s_t v;
  typedef struct packed signed { logic [7:0] x; } s_t;
  typedef type(v) t_t;
endmodule
)";
    const char *argv[] = {"ebmc", "--frontend", "slang-strict", path.c_str()};
    cmdlinet cmd;
    REQUIRE_FALSE(cmd.parse(4, argv, "(frontend):"));
    null_message_handlert quiet;
    const auto model = slang_elaborate(cmd, quiet);
    REQUIRE(model.has_value());
    const auto &symbols = model->symbol_table;
    const auto &record = symbols.lookup_ref("Verilog::$root.main.s_t").type;
    CHECK(record.get_bool(ID_signed));
    CHECK(symbols.lookup_ref("Verilog::$root.main.t_t").type == record);
  }

  const auto require_strict_gap =
    [](const std::string &sv, const std::string &reason)
  {
    temporary_filet fixture{"typedef-gap", ".sv"};
    const auto path = fixture();
    std::ofstream(path) << sv;
    const char *argv[] = {
      "ebmc", "--frontend", "slang-strict", "--top", "main", path.c_str()};
    cmdlinet cmd;
    REQUIRE_FALSE(cmd.parse(6, argv, "(frontend):(top):"));
    std::ostringstream out;
    stream_message_handlert msg{out};
    CAPTURE(sv, reason);
    try
    {
      slang_elaborate(cmd, msg);
      FAIL("Expected strict mode to reject unsupported typedef shape");
    }
    catch(const ebmc_errort &error)
    {
      CAPTURE(error.what());
      CHECK(error.exit_code() == 2);
      CHECK(error.what().find(reason) != std::string::npos);
    }
  };
  require_strict_gap(
    R"(
module child(p, o);
  typedef struct packed { logic [3:0] lo; logic [3:0] hi; } pair_s;
  typedef pair_s [1:0] arr_t;
  input arr_t p;
  output logic o;
  assign o = p[0].lo[0];
endmodule
module main(input bit clk, input logic [15:0] x, output logic y);
  child u(.p(x), .o(y));
endmodule
)",
    "unregistered typedef");
  require_strict_gap(
    R"(
module main(input bit clk, input logic [7:0] x, output logic [7:0] y);
  function automatic logic [7:0] f(input logic [7:0] a);
    typedef logic [7:0] local_t;
    local_t t;
    t = a;
    return t;
  endfunction
  assign y = f(x);
endmodule
)",
    "subroutine member TypeAlias");
}

TEST_CASE(
  "Temporal cost hazards downgrade only on safe single-clock retry",
  "[ebmc][verilog]")
{
  const auto check_retry =
    [](const std::string &sv, bool expect_retry, const std::string &expected)
  {
    temporary_filet file{"cost-retry", ".sv"};
    const auto path = file();
    std::ofstream(path) << sv;
    const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
    cmdlinet cmdline;
    REQUIRE_FALSE(cmdline.parse(4, argv, "(frontend):(slang-clock-mode):"));
    cmdline.set("slang-clock-mode", "single");
    std::ostringstream output;
    stream_message_handlert messages{output};
    CAPTURE(sv, expect_retry, expected);
    if(expect_retry)
    {
      const auto model = slang_elaborate(cmdline, messages);
      CHECK_FALSE(model.has_value());
      CHECK(output.str().find(expected) != std::string::npos);
      CHECK(output.str().find("on retry; native decides") != std::string::npos);
      CHECK(output.str().find("using --frontend ebmc") != std::string::npos);
      CHECK(output.str().find("warning: ignoring ") == std::string::npos);
    }
    else
    {
      try
      {
        slang_elaborate(cmdline, messages);
        FAIL("Expected exit 2 blocking retry");
      }
      catch(const ebmc_errort &error)
      {
        CAPTURE(error.what());
        CHECK(error.exit_code() == 2);
        CHECK(error.what().find(expected) != std::string::npos);
        CHECK(
          output.str().find("on retry; native decides") == std::string::npos);
        CHECK(output.str().find("using --frontend ebmc") == std::string::npos);
      }
    }
  };

  // Unsafe hazards dominate cost hazards in both orders, within one property
  // and across separate assertions.
  check_retry(
    R"(
checker unused_chk; endchecker
module main(input bit clk, a, b, d);
  p: assert property (@(posedge clk) (always[0:19] always[0:19] a) and (not (a ##1 b |-> d)));
endmodule
)",
    false,
    "negated timed implication on retry");
  check_retry(
    R"(
checker unused_chk; endchecker
module main(input bit clk, a, b, d);
  p: assert property (@(posedge clk) (not (a ##1 b |-> d)) and (always[0:19] always[0:19] a));
endmodule
)",
    false,
    "negated timed implication on retry");
  check_retry(
    R"(
checker unused_chk; endchecker
module main(input bit clk, a, b, d);
  p1: assert property (@(posedge clk) always[0:19] always[0:19] a);
  p2: assert property (@(posedge clk) not (a ##1 b |-> d));
endmodule
)",
    false,
    "negated timed implication on retry");
  check_retry(
    R"(
checker unused_chk; endchecker
module main(input bit clk, a, b, d);
  p1: assert property (@(posedge clk) not (a ##1 b |-> d));
  p2: assert property (@(posedge clk) always[0:19] always[0:19] a);
endmodule
)",
    false,
    "negated timed implication on retry");

  // Large bounds (> 4096) and path-summed deep nesting (> 4096 cycles) stay
  // unsafe on retry, including nested nexttime, chained implications, ranged
  // delays, and named-sequence propagation.
  check_retry(
    R"(
checker unused_chk; endchecker
module main(input bit clk, b);
  p: assert property (@(posedge clk) s_nexttime[65536] b);
endmodule
)",
    false,
    "unsafe temporal bound on retry");

  auto nest_op = [](const std::string &op, unsigned k, unsigned depth)
  {
    std::string e = "b";
    for(unsigned i = 0; i < depth; ++i)
      e = op + "[" + std::to_string(k) + "] (" + e + ")";
    return e;
  };
  check_retry(
    "checker unused_chk; endchecker\nmodule main(input bit clk, b);\n"
    "  p: assert property (@(posedge clk) " +
      nest_op("s_nexttime", 2000, 33) + ");\nendmodule\n",
    false,
    "temporal nesting deeper than 4096 cycles on retry");
  check_retry(
    "checker unused_chk; endchecker\nmodule main(input bit clk, b);\n"
    "  p: assert property (@(posedge clk) " +
      nest_op("nexttime", 4000, 17) + ");\nendmodule\n",
    false,
    "temporal nesting deeper than 4096 cycles on retry");

  auto nest_impl = [](const std::string &delay, unsigned depth)
  {
    std::string e = "b";
    for(unsigned i = 0; i < depth; ++i)
      e = "(a " + delay + " b |=> " + e + ")";
    return "(always[0:19] always[0:19] a) and " + e;
  };
  check_retry(
    "checker unused_chk; endchecker\nmodule main(input bit clk, a, b);\n"
    "  p: assert property (@(posedge clk) " +
      nest_impl("##4000", 17) + ");\nendmodule\n",
    false,
    "temporal nesting deeper than 4096 cycles on retry");
  check_retry(
    "checker unused_chk; endchecker\nmodule main(input bit clk, a, b);\n"
    "  p: assert property (@(posedge clk) " +
      nest_impl("##[3999:4000]", 2) + ");\nendmodule\n",
    false,
    "temporal nesting deeper than 4096 cycles on retry");
  check_retry(
    R"(
checker unused_chk; endchecker
module main(input bit clk, a, b);
  sequence long_s; a ##4000 b; endsequence
  p: assert property (@(posedge clk) (always[0:19] always[0:19] a) and (long_s |=> long_s |=> b));
endmodule
)",
    false,
    "temporal nesting deeper than 4096 cycles on retry");

  // Few-term deep nesting (including the 4097-cycle boundary) also rejects
  // on the first pass (strict exit 2, relaxed local unsupported).
  require_property_gap(
    R"(
module main(input bit clk, a, b);
  deep: assert property (@(posedge clk) a ##4000 b |=> a ##4000 b |=> b);
endmodule
)",
    "deep",
    "temporal nesting deeper than 4096 cycles");
  require_property_gap(
    R"(
module main(input bit clk, a, b);
  deep: assert property (@(posedge clk) a ##[4096:4097] b);
endmodule
)",
    "deep",
    "temporal nesting deeper than 4096 cycles");
  check_retry(
    R"(
checker unused_chk; endchecker
module main(input bit clk, a, b);
  p: assert property (@(posedge clk) a ##[4096:4097] b |-> a);
endmodule
)",
    false,
    "temporal nesting deeper than 4096 cycles on retry");

  // Single-clock gate: multi-clock, cross-module second clock, explicit-clock
  // $past on a second clock, initial-block edge on a second clock, derived
  // clock, and negedge clock all keep cost hazards fatal on retry.
  check_retry(
    R"(
checker unused_chk; endchecker
module main(input bit clk1, clk2, a, b);
  logic r1, r2;
  always @(posedge clk1) r1 <= a;
  always @(posedge clk2) r2 <= b;
  p: assert property (@(posedge clk1) always[0:19] always[0:19] (r1 == r2));
endmodule
)",
    false,
    "temporal expansion exceeds 4096 terms on retry");
  check_retry(
    R"(
checker unused_chk; endchecker
module child(input bit c, d, output logic q);
  always @(posedge c) q <= d;
endmodule
module main(input bit clk1, clk2, a);
  logic q1, q2;
  always @(posedge clk1) q1 <= a;
  child u(.c(clk2), .d(a), .q(q2));
  p: assert property (@(posedge clk1) always[0:19] always[0:19] (q1 == q2));
endmodule
)",
    false,
    "temporal expansion exceeds 4096 terms on retry");
  check_retry(
    R"(
checker unused_chk; endchecker
module main(input bit clk, clk2, a);
  p: assert property (@(posedge clk) always[0:19] always[0:19] (a == $past(a, 1, , @(posedge clk2))));
endmodule
)",
    false,
    "temporal expansion exceeds 4096 terms on retry");
  check_retry(
    R"(
checker unused_chk; endchecker
module main(input bit clk, clk2, a);
  logic q;
  always @(posedge clk) q <= a;
  initial @(posedge clk2) q = 1'b0;
  p: assert property (@(posedge clk) always[0:19] always[0:19] q);
endmodule
)",
    false,
    "temporal expansion exceeds 4096 terms on retry");
  check_retry(
    R"(
checker unused_chk; endchecker
module main(input bit clk, a);
  wire gclk = clk & a;
  logic q;
  always @(posedge gclk) q <= a;
  p: assert property (@(posedge clk) always[0:19] always[0:19] q);
endmodule
)",
    false,
    "temporal expansion exceeds 4096 terms on retry");
  check_retry(
    R"(
checker unused_chk; endchecker
module main(input bit clk, a);
  logic q;
  always @(negedge clk) q <= a;
  p: assert property (@(posedge clk) always[0:19] always[0:19] q);
endmodule
)",
    false,
    "temporal expansion exceeds 4096 terms on retry");
  check_retry(
    R"(
checker unused_chk; endchecker
module main(input bit clk1, clk2, a);
  logic q;
  always @(posedge clk1) q <= a;
  property p_other; @(posedge clk2) q; endproperty
  p1: assert property (p_other);
  p2: assert property (@(posedge clk1) always[0:19] always[0:19] q);
endmodule
)",
    false,
    "temporal expansion exceeds 4096 terms on retry");

  // Single-clock designs (including recognized async reset and cross-module
  // direct port aliasing) downgrade cost hazards with the retry warning.
  check_retry(
    R"(
checker unused_chk; endchecker
module main(input bit clk, rst_n, a);
  logic q;
  always_ff @(posedge clk or negedge rst_n)
    if(!rst_n) q <= 1'b0;
    else q <= a;
  p: assert property (@(posedge clk) always[0:19] always[0:19] q);
endmodule
)",
    true,
    "temporal expansion exceeds 4096 terms");
  check_retry(
    R"(
checker unused_chk; endchecker
module child(input bit c, d, output logic q);
  always @(posedge c) q <= d;
endmodule
module main(input bit clk, a);
  logic q;
  child u(.c(clk), .d(a), .q(q));
  p: assert property (@(posedge clk) always[0:1] strong(q[*3]));
endmodule
)",
    true,
    "temporal expansion with compound sequence");
}

TEST_CASE("Slang registers as a typed front end", "[ebmc][frontend]")
{
  slang_register_frontend(); // no second entry
  CHECK(typed_frontends().size() == 1);
  auto *frontend = find_typed_frontend("slang");
  REQUIRE(frontend != nullptr);
  CHECK(frontend == find_typed_frontend("slang-strict"));
  for(const auto *other : {"", "ebmc", "Slang", "slang-relaxed"})
    CHECK(find_typed_frontend(other) == nullptr);
  CHECK(
    frontend_selector_error() ==
    "--frontend expects ebmc, slang, or slang-strict");

  resident_open_optionst options;
  options.files = {"main.sv"};
  null_message_handlert messages;
  const auto opened =
    resident_sessiont::open(options, messages, "slang-relaxed");
  REQUIRE(std::holds_alternative<resident_errort>(opened));
  CHECK(std::get<resident_errort>(opened).message == frontend_selector_error());
}

TEST_CASE("Abstract boundaries have no drive or storage policy", "[ebmc][resident]")
{
  temporary_filet fixture{"boundary", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << R"(
`unconnected_drive pull1
module leaf(input wire a, output tri1 y);
  assign y = a;
endmodule
`nounconnected_drive
module main(input wire clk);
  tri0 lo; tri1 hi; trireg charge; supply0 gnd; supply1 vdd;
  wand both; wor either; triand all_bits; trior any_bit;
  (* anyconst *) wire fixed;
  (* anyseq *) logic fresh;
  logic signed [3:0] data = -1;
  bit [1:0] words[2];
  leaf u();
  p: assert property (@(posedge clk)
    lo || hi || charge || gnd || vdd || both || either || all_bits ||
    any_bit || fixed || fresh || data[1] || words[0][0] || u.y || u.a);
endmodule
)";
  const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
  cmdlinet cmd;
  REQUIRE_FALSE(cmd.parse(4, argv, "(frontend):"));
  null_message_handlert messages;
  auto design = find_typed_frontend("slang")->open_lazy(cmd, messages);
  typed_frontend_queryt query;
  query.properties = {"main.p"};
  query.predicate_only = true;
  verilog_ebmc_languaget language{cmd, messages};
  language.typed_frontend = [&](const cmdlinet &, message_handlert &handler)
  { return design->lower(query, handler, nullptr); };
  auto model = language.transition_system();
  REQUIRE(model.has_value());
  REQUIRE(model->abstract_symbols.size() == 15);
  for(const auto &id : model->abstract_symbols)
  {
    CAPTURE(id);
    const auto &s = model->symbol_table.lookup_ref(id);
    CHECK_FALSE(s.is_state_var);
    CHECK_FALSE(s.is_lvalue);
    CHECK(formal_choice(s.type).empty());
    CHECK((net_kind(s.type).empty() || net_kind(s.type) == ID_wire));
    model->trans_expr.visit_pre([&](const exprt &e) {
      CHECK(e.get(ID_identifier) != id);
    });
  }
  CHECK(model->symbol_table.lookup_ref("Verilog::$root.main.data").type.id() == ID_signedbv);
  CHECK(model->symbol_table.lookup_ref("Verilog::$root.main.words").type.id() == ID_array);
}

TEST_CASE("Slang lowers only demanded instance drivers", "[ebmc][resident]")
{
  temporary_filet fixture{"demand", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << R"(
module leaf(input wire clk, d, output logic q);
  logic extra;
  always_ff @(posedge clk) begin q <= d; extra <= !d; end
endmodule
module monitor(input wire clk, q);
  valid: assert property (@(posedge clk) q || !q);
endmodule
bind leaf monitor m(.clk(clk), .q(q));
module main(input wire clk, d);
  wire x, y;
  leaf src(clk, d, x);
  leaf \lane[0] (clk, x, y);
  for(genvar i=0;i<2;i++) begin: g
    wire z;
    leaf child(clk, d, z);
  end
  only: assume property (@(posedge clk) src.q);
  out: assert property (@(posedge clk) \lane[0] .q == y);
  property relation;
    @(posedge clk) src.q == x;
  endproperty
  named: assert property (relation);
endmodule
)";
  const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
  cmdlinet cmd;
  REQUIRE_FALSE(cmd.parse(4, argv, "(frontend):"));
  null_message_handlert messages;
  auto open = find_typed_frontend("slang")->open_lazy(cmd, messages);
  std::ofstream(path) << "module replaced; endmodule\n";
  const irep_idt src = "Verilog::$root.main.src.q";
  const irep_idt lane = R"(Verilog::$root.main.\lane[0] .q)";
  typed_frontend_queryt query;
  query.properties = {"main.out"};
  query.cuts = {R"(\lane[0] .d)"};
  query.defer_assumptions = true;
  auto first = open->lower(query, messages, nullptr);
  REQUIRE(first.abstract_model);
  CHECK(first.deferred_assumptions);
  CHECK_FALSE(first.symbol_table.has_symbol(src));
  CHECK_FALSE(first.symbol_table.has_symbol("Verilog::$root.main.only"));
  CHECK(first.symbol_table.has_symbol(lane));

  query.defer_assumptions = false;
  verilog_ebmc_languaget language{cmd, messages};
  language.typed_frontend = [&](const cmdlinet &, message_handlert &handler)
  {
    auto result = open->lower(query, handler, nullptr);
    REQUIRE(result.abstract_model);
    CHECK(result.abstract_symbols.count(src) == query.required.empty());
    return result;
  };
  auto boxed = language.transition_system();
  REQUIRE(boxed.has_value());
  CHECK(boxed->symbol_table.has_symbol("Verilog::$root.main.only"));
  CHECK_FALSE(boxed->symbol_table.lookup_ref(src).is_state_var);
  CHECK(boxed->symbol_table.lookup_ref(lane).is_state_var);
  CHECK(boxed->verilog_bound_input_ports.count(
    R"(Verilog::$root.main.\lane[0] .d)"));

  query.required.insert(src);
  auto refined = language.transition_system();
  REQUIRE(refined.has_value());
  CHECK(refined->symbol_table.lookup_ref(src).is_state_var);
  CHECK_FALSE(boxed->symbol_table.lookup_ref(src).is_state_var);

  query = {};
  query.properties = {"main.g[1].child.m.valid"};
  query.defer_assumptions = true;
  auto bound = open->lower(query, messages, nullptr);
  REQUIRE(bound.abstract_model);
  CHECK(bound.symbol_table.has_symbol("Verilog::$root.main.g[1].child.q"));
  CHECK_FALSE(
    bound.symbol_table.has_symbol("Verilog::$root.main.g[0].child.q"));
  query.full = true;
  auto complete = open->lower(query, messages, nullptr);
  CHECK_FALSE(complete.abstract_model);
  CHECK(complete.symbol_table.has_symbol(src));
  CHECK(complete.symbol_table.has_symbol("Verilog::$root.main.g[0].child.q"));
  query = {};
  query.properties = {"main.named"};
  query.cuts = {"src.q"};
  auto grouped = open->lower(query, messages, nullptr);
  REQUIRE(grouped.abstract_model);
  CHECK(grouped.symbol_table.has_symbol("Verilog::$root.main.relation"));
  CHECK(grouped.symbol_table.lookup_ref("Verilog::$root.main.src.extra")
          .is_lvalue);

  query = {};
  query.properties = {"main.src.injected"};
  query.inject = {{"leaf", R"(
    bit prior;
    always_ff @(posedge clk) prior <= q;
    injected: assert property (@(posedge clk) prior == q);
  )"}};
  std::unique_ptr<typed_frontend_sessiont> session;
  std::optional<verilog_elaborationt> model;
  language.elaboration = &model;
  language.typed_frontend = [&](const cmdlinet &, message_handlert &handler)
  { return open->lower(query, handler, &session); };
  REQUIRE(language.transition_system());
  REQUIRE(model->abstract_model);
  const auto injected = find_typed_frontend("slang")->inject(
    *model,
    verilog_instance_ordert(*model),
    query.inject,
    session.get(),
    messages);
  CHECK(injected.properties.size() == 4);
  CHECK_FALSE(injected.monitor.symbols.empty());

  // Only unselected assertions establish the clock of this host.
  query.properties = {"main.injected"};
  query.defer_assumptions = true;
  query.inject = {{"main", R"(
    bit prior;
    always_ff @(posedge clk) prior <= d;
    injected: assert property (@(posedge clk) prior == d);
  )"}};
  REQUIRE(language.transition_system());
  REQUIRE_FALSE(model->abstract_model);
  const auto top = find_typed_frontend("slang")->inject(
    *model,
    verilog_instance_ordert(*model),
    query.inject,
    session.get(),
    messages);
  CHECK(top.properties.size() == 1);
  CHECK_FALSE(top.monitor.symbols.empty());
}

TEST_CASE(
  "Slang retains reset decisions across cone queries",
  "[ebmc][resident]")
{
  temporary_filet fixture{"history", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << R"(
module main(input logic clk, rst, d);
  logic q1, q2, spare;
  always_ff @(posedge clk) begin q1 <= d; q2 <= q1; end
  always_ff @(posedge clk) spare <= !d;
  warm: assert property (@(posedge clk) disable iff (rst) $past(q1) == q2);
  guard: assume property (@(posedge clk) rst);
  data: assume property (@(posedge clk) q1 == q2);
  remote: assume property (@(posedge clk) spare);
endmodule
)";
  const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
  cmdlinet cmd;
  REQUIRE_FALSE(cmd.parse(4, argv, "(frontend):(reset):"));
  null_message_handlert messages;
  slang_initial_reset("main.rst");
  auto design = find_typed_frontend("slang")->open_lazy(cmd, messages);
  slang_initial_reset("");
  typed_frontend_queryt query;
  query.properties = {"main.warm"};
  query.defer_assumptions = true;
  const irep_idt q1 = "Verilog::$root.main.q1";
  auto first = design->lower(query, messages, nullptr);
  REQUIRE(first.abstract_model);
  CHECK(first.abstract_symbols.count(q1));
  CHECK(first.deferred_assumptions);
  CHECK(first.symbol_table.has_symbol("Verilog::$root.main.guard"));
  CHECK(first.symbol_table.has_symbol("Verilog::$root.main.data"));
  CHECK_FALSE(first.symbol_table.has_symbol("Verilog::$root.main.spare"));
  query.defer_assumptions = false;
  query.cuts = {"spare"};
  CHECK(design->lower(query, messages, nullptr).abstract_symbols.count(q1));
  query.required.insert(q1);
  CHECK_FALSE(
    design->lower(query, messages, nullptr).abstract_symbols.count(q1));
  query.predicate_only = true;
  for(bool cli : {false, true, false})
  {
    query.cli_cuts = cli;
    auto model = design->lower(query, messages, nullptr);
    CHECK(model.abstract_model);
    CHECK_FALSE(model.abstract_symbols.count(q1));
    const auto &p = model.symbol_table.lookup_ref("Verilog::$root.main.warm");
    CHECK(p.type.get("#slang_unsupported").empty() == !cli);
  }
  // Re-enter while the outer CLI cut has disabled its own history proof.
  struct nested_handlert : null_message_handlert
  {
    std::function<void()> callback;
    void print(unsigned, const std::string &text) override
    {
      if(text.find("slang frontend: unsupported") != std::string::npos)
        callback();
    }
  } nested;
  nested.set_verbosity(10);
  bool retained = false;
  nested.callback = [&]
  {
    auto inner = design->lower(query, messages, nullptr);
    retained = inner.symbol_table.lookup_ref("Verilog::$root.main.warm")
                 .type.get("#slang_unsupported").empty();
  };
  auto outer = query;
  outer.cli_cuts = true;
  REQUIRE(design->lower(outer, nested, nullptr).abstract_model);
  CHECK(retained);
  query.cuts = {"spa*"};
  CHECK_FALSE(design->lower(query, messages, nullptr).abstract_model);
  query.cuts.clear();
  cmd.set("reset", "main.q1 && main.q2");
  auto custom = find_typed_frontend("slang")->open_lazy(cmd, messages);
  CHECK_FALSE(custom->lower(query, messages, nullptr).abstract_model);
}

TEST_CASE(
  "Slang distinguishes address reads from input writes",
  "[ebmc][resident]")
{
  temporary_filet fixture{"address", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << R"(
module memory(input wire clk, addr);
  logic words[0:1];
  initial $readmemh("unused.hex", words);
  always @(posedge clk) words[addr] <= 1'b1;
  always_comb assert (!addr) else $warning("high address");
endmodule
module main(input wire clk, addr);
  memory m(clk, addr);
  valid: assert property (@(posedge clk) addr || !addr);
endmodule
)";
  const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
  cmdlinet cmd;
  REQUIRE_FALSE(cmd.parse(4, argv, "(frontend):"));
  null_message_handlert messages;
  auto design = find_typed_frontend("slang")->open_lazy(cmd, messages);
  typed_frontend_queryt query;
  query.properties = {"main.valid"};
  auto model = design->lower(query, messages, nullptr);
  CHECK(model.abstract_model);
  CHECK_FALSE(model.symbol_table.has_symbol("Verilog::$root.main.m.words"));
}

TEST_CASE(
  "Slang inventories predicates and keeps unconstrained guard data",
  "[ebmc][resident]")
{
  temporary_filet fixture{"inventory", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << R"(
module main(input wire clk, rst, d);
  logic source, spare, assertion_mask, assumption_mask;
  always_ff @(posedge clk) assertion_mask <= source;
  always_ff @(posedge clk) assumption_mask <= d;
  always_ff @(posedge clk) source <= d;
  always_ff @(posedge clk) spare <= !d;
  wire \data[0] ;
  assign \data[0] = source;
  \check[0] : assert property (@(posedge clk) disable iff (rst) \data[0] );
  seen: cover property (@(posedge clk) disable iff (rst || assertion_mask) spare);
  env: assume property (@(posedge clk) disable iff (assumption_mask) d == spare);
endmodule
)";
  const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
  cmdlinet cmd;
  REQUIRE_FALSE(cmd.parse(4, argv, "(frontend):(show-properties)"));
  cmd.set("show-properties");
  null_message_handlert messages;
  auto design = find_typed_frontend("slang")->open_lazy(cmd, messages);
  const auto &snapshot = *design;
  const irep_idt source = "Verilog::$root.main.source";
  typed_frontend_queryt query;
  query.defer_assumptions = true;
  query.predicate_only = true;
  auto all = snapshot.lower(query, messages, nullptr);
  REQUIRE(all.abstract_model);
  CHECK_FALSE(all.deferred_assumptions);
  for(const auto *name : {"check[0]", "seen", "env"})
    CHECK(all.symbol_table.has_symbol(std::string("Verilog::$root.main.") + name));
  CHECK_FALSE(all.symbol_table.has_symbol(source));
  CHECK(all.abstract_symbols.count("Verilog::$root.main.assertion_mask"));
  CHECK_FALSE(all.abstract_symbols.count("Verilog::$root.main.assumption_mask"));
  CHECK(all.abstract_symbols.count("Verilog::$root.main.spare"));

  register_language(new_verilog_language);
  format_hooks();
  const auto ledger = [&](bool full)
  {
    auto request = query;
    request.full = full;
    verilog_ebmc_languaget language{cmd, messages};
    language.typed_frontend = [&](const cmdlinet &, message_handlert &handler)
    { return snapshot.lower(request, handler, nullptr); };
    auto model = language.transition_system();
    REQUIRE(model.has_value());
    auto properties =
      ebmc_propertiest::from_command_line(cmd, *model, messages);
    REQUIRE(properties.properties.size() == 3);
    std::ostringstream result;
    for(const auto &p : properties.properties)
    {
      result << p.name << ' ' << p.location.as_string();
      if(p.is_assumption())
        result << ' ' << format(p.original_expr);
      result << '\n';
    }
    return result.str();
  };
  const auto inventory = ledger(false);
  CHECK(inventory == ledger(true));

  query.properties = {"main.seen"};
  auto probe = snapshot.lower(query, messages, nullptr);
  CHECK(probe.symbol_table.has_symbol(source));
  CHECK_FALSE(probe.abstract_symbols.count("Verilog::$root.main.assertion_mask"));

  query.predicate_only = false;
  query.properties = {R"(main.\check[0] )"};
  auto model = snapshot.lower(query, messages, nullptr);
  REQUIRE(model.abstract_model);
  CHECK(model.symbol_table.has_symbol(source));
  CHECK_FALSE(model.abstract_symbols.count(source));
  query.cuts = {R"(\data[0] )"};
  auto cut = snapshot.lower(query, messages, nullptr);
  REQUIRE(cut.abstract_model);
  CHECK(cut.abstract_symbols.count(source));
}

TEST_CASE(
  "Slang isolates unreachable primitive, alias, inout and interface scopes",
  "[ebmc][resident]")
{
  temporary_filet fixture{"opaque", ".sv"};
  const auto path = fixture();
  std::ofstream(path) << R"(
interface channel; wire value; endinterface
module tap(channel bus, input wire d, output wire y);
  assign y = d;
endmodule
module pin(inout wire pad, input wire d);
  assign pad = d;
endmodule
module shorted(input wire d, output wire z);
  wire a, b;
  alias a = b;
  assign b = d;
  assign z = a;
endmodule
module observer(input wire clk, d, output wire x);
  clocking cb @(posedge clk); endclocking
  assign x = d;
endmodule
module main(input wire clk, d);
  wire x, y, z, pad, g;
  wire [1:0] pins;
  channel bus();
  tap t(bus, d, y);
  pin p(pad, d);
  pin bit_pad(pins[1], d);
  shorted s(d, z);
  observer o(clk, d, x);
  and a(g, d, d);
  independent: assert property (@(posedge clk) d);
  gate_read: assert property (@(posedge clk) g);
  pad_read: assert property (@(posedge clk) pad);
  bit_read: assert property (@(posedge clk) pins[1]);
  alias_read: assert property (@(posedge clk) z);
  internal_read: assert property (@(posedge clk) s.b);
  interface_read: assert property (@(posedge clk) y);
  clocked_read: assert property (@(posedge clk) x);
endmodule
)";
  const char *argv[] = {"ebmc", "--frontend", "slang", path.c_str()};
  cmdlinet cmd;
  REQUIRE_FALSE(cmd.parse(4, argv, "(frontend):"));
  null_message_handlert messages;
  auto design = find_typed_frontend("slang")->open_lazy(cmd, messages);
  typed_frontend_queryt query;
  query.properties = {"main.independent"};
  auto local = design->lower(query, messages, nullptr);
  REQUIRE(local.abstract_model);
  CHECK_FALSE(local.symbol_table.has_symbol("Verilog::$root.main.p"));
  CHECK_FALSE(local.symbol_table.has_symbol("Verilog::$root.main.g"));
  CHECK_FALSE(local.symbol_table.has_symbol("Verilog::$root.main.s"));
  for(const auto *name :
      {"gate_read", "pad_read", "bit_read", "alias_read", "internal_read",
       "interface_read", "clocked_read"})
  {
    CAPTURE(name);
    query.properties = {std::string("main.") + name};
    CHECK_FALSE(design->lower(query, messages, nullptr).abstract_model);
  }
  query.predicate_only = true;
  for(const auto *name : {"gate_read", "pad_read", "bit_read", "internal_read"})
  {
    CAPTURE(name);
    query.properties = {std::string("main.") + name};
    CHECK_FALSE(design->lower(query, messages, nullptr).abstract_model);
  }

  std::ofstream(path) << R"(
module main(input wire clk, d);
  wire a, b;
  alias a = b;
  independent: assert property (@(posedge clk) d);
endmodule
)";
  auto top = find_typed_frontend("slang")->open_lazy(cmd, messages);
  query = {};
  query.properties = {"main.independent"};
  CHECK_FALSE(top->lower(query, messages, nullptr).abstract_model);
}
