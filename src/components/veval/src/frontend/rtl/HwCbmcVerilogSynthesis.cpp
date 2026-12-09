// SPDX-License-Identifier: BSD-3-Clause
// Imported from diffblue/hw-cbmc, src/verilog/verilog_synthesis.cpp.
// Upstream: 1a4ffdbffae877b7a7c1bf908de82ed07eafc858, with Veval frontend patches.
// Original author notice follows; see LICENSE.hw-cbmc and HwCbmcProvenance.md.

/*******************************************************************\

Module: Verilog Synthesis

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "HwCbmcVerilogSynthesis.h"
#include "HwCbmcVerilogSynthesisClass.h"
#include "frontend/sva/PropertyMonitor.h"

static transt verilog_synthesis_indexed(
  symbol_table_baset &,
  const irep_idt &,
  verilog_standardt,
  bool,
  bool,
  message_handlert &,
  std::shared_ptr<verilog_synthesist::symbol_name_indext>);

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/ebmc_util.h>
#include <util/expr_util.h>
#include <util/identifier.h>
#include <util/mathematical_types.h>
#include <util/simplify_expr.h>
#include <util/simplify_expr_class.h>
#include <util/std_expr.h>

#include <ebmc/ebmc_error.h>

#include <verilog/aval_bval_encoding.h>
#include <verilog/verilog_bits.h>
#include "util/verilog/ExpressionPrinter.h"
#include <verilog/sva_expr.h>
#include <verilog/verilog_expr.h>
#include <verilog/verilog_initializer.h>
#include <verilog/verilog_lowering.h>
#include <verilog/verilog_typecheck_expr.h>

#include <cassert>
#include <functional>
#include <map>
#include <set>

namespace {

class elaborated_verilog_expressiont final : public verilog_typecheck_exprt
{
public:
  using verilog_typecheck_exprt::verilog_typecheck_exprt;

protected:
  void elaborate_symbol_rec(irep_idt) override
  {
    // Synthesis only folds expressions whose symbols are already elaborated.
  }
};

} // namespace

// Preserve sharing in a pure expression as lexical let bindings. These are
// combinational expressions, not design wires or additional temporal state.
static exprt compact_sva_function(const exprt &root)
{
  std::map<const void *, std::size_t> uses;
  std::function<void(const exprt &)> count = [&](const exprt &e)
  {
    if(++uses[&e.get_sub()] != 1 || e.id() == ID_verilog_past)
      return;
    for(const auto &op : e.operands())
      count(op);
  };
  count(root);
  if(uses.size() < 32)
    return root;
  std::map<const void *, exprt> mapped;
  std::vector<std::pair<symbol_exprt, exprt>> bindings;
  std::function<exprt(const exprt &)> convert = [&](const exprt &e)
  {
    auto key = &e.get_sub();
    auto found = mapped.find(key);
    if(found != mapped.end())
      return found->second;
    auto value = e;
    // Sampled operands are evaluated at the assertion clock. Keep their
    // expressions intact so they can be lifted out of the combinational
    // helper without referring to its current-cycle local bindings.
    if(e.id() != ID_verilog_past)
      for(auto &op : value.operands())
        op = convert(op);
    if(uses.at(key) > 1 && !e.operands().empty() &&
       (e.type().id() == ID_bool || can_cast_type<bitvector_typet>(e.type())))
    {
      symbol_exprt variable{"__cf_fn_tmp_" + std::to_string(bindings.size()),
                            e.type()};
      variable.set("#veval_sva_function_local", true);
      bindings.emplace_back(variable, value);
      value = variable;
    }
    mapped.emplace(key, value);
    return value;
  };
  auto result = convert(root);
  for(auto it = bindings.rbegin(); it != bindings.rend(); ++it)
    result = let_exprt{it->first, it->second, result};
  if(!bindings.empty())
    result.set("#veval_sva_compact_function", true);
  return result;
}

// Constant bit updates may completely overwrite an initially unknown packed
// local/return value. Keep the last write to each bit and discard the old
// value only when every bit is covered. Reads in the written values still
// undergo the ordinary uninitialized-local check.
static exprt remove_overwritten_sva_bits(const exprt &root)
{
  std::map<const void *, exprt> mapped;
  std::function<exprt(const exprt &)> convert = [&](const exprt &expression)
  {
    const auto key = &expression.get_sub();
    auto found = mapped.find(key);
    if(found != mapped.end())
      return found->second;
    if(expression.id() == ID_with &&
       can_cast_type<bitvector_typet>(expression.type()))
    {
      const auto width = to_bitvector_type(expression.type()).get_width();
      std::map<std::size_t, exprt> bits;
      const exprt *current = &expression;
      while(current->id() == ID_with && current->type() == expression.type())
      {
        const auto &update = to_with_expr(*current);
        auto position = numeric_cast<mp_integer>(update.where());
        if(!position || *position < 0 || *position >= width)
          break;
        bits.emplace(numeric_cast_v<std::size_t>(*position),
                     update.new_value());
        if(bits.size() == width)
        {
          exprt::operandst operands;
          for(auto bit = bits.rbegin(); bit != bits.rend(); ++bit)
            operands.push_back(convert(bit->second));
          exprt result =
              concatenation_exprt{std::move(operands), expression.type()};
          mapped.emplace(key, result);
          return result;
        }
        current = &update.old();
      }
    }
    auto result = expression;
    for(std::size_t i = 0; i < expression.operands().size(); ++i)
    {
      const auto &old_operand = expression.operands()[i];
      const auto new_operand = convert(old_operand);
      if(&old_operand.get_sub() != &new_operand.get_sub())
        result.operands()[i] = new_operand;
    }
    mapped.emplace(key, result);
    return result;
  };
  return convert(root);
}

/*******************************************************************\

Function: verilog_synthesist::synth_expr

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_synthesist::simplify_sva_expression(const exprt &original)
{
  const void *identity = &original.get_sub();
  auto cached = pure_sva_simplified.find(identity);
  if(cached != pure_sva_simplified.end())
    return cached->second.second;
  auto expression = original;
  for(auto &operand : expression.operands())
    operand = simplify_sva_expression(operand);
  // Children have already been simplified once. Calling the recursive
  // simplifier here revisits the shared loop prefix exponentially.
  simplify_exprt simplifier(ns);
  exprt result;
  if(expression.id() == ID_if && to_if_expr(expression).cond().is_constant())
  {
    const auto &conditional = to_if_expr(expression);
    result = conditional.cond().is_true() ? conditional.true_case()
                                          : conditional.false_case();
  }
  else if(expression.id() == ID_typecast &&
          !to_typecast_expr(expression).op().is_constant())
  {
    // The generic node simplifier recursively distributes Boolean casts
    // through conditionals. Keep the exact typed cast instead of expanding
    // the already-shared numerical DAG a second time.
    const auto &operand = to_typecast_expr(expression).op();
    result = expression.type() == operand.type() ? operand : expression;
  }
  else if(expression.id() == ID_concatenation &&
          std::any_of(
              expression.operands().begin(), expression.operands().end(),
              [](const exprt &operand) { return !operand.is_constant(); }))
  {
    // Concatenation simplification also invokes recursive cast distribution.
    // A reduction tree passes large shared arithmetic results into later
    // calls; preserve this exact concatenation instead of expanding them.
    result = expression;
  }
  else
    result = simplifier.simplify_node(expression).expr;
  pure_sva_simplified.emplace(identity, std::make_pair(original, result));
  // Later statements receive the simplified DAG, not the pre-simplification
  // nodes. Remember that identity as well or every nested call reprocesses
  // and copies the entire already-simplified prefix.
  const exprt &stable_result = result;
  pure_sva_simplified.emplace(&stable_result.get_sub(),
                              std::make_pair(result, result));
  return result;
}

exprt verilog_synthesist::synth_expr(exprt expr, symbol_statet symbol_state)
{
  const auto xz_operator = veval::sva::xzConstruct(expr);
  // First lower any Verilog-specific expressions
  auto lowered = verilog_lowering(std::move(expr));

  // Now replace symbols by known values, and expand
  // function definitions.
  auto synthesized = synth_expr_rec(std::move(lowered), symbol_state);
  // Function and property expansion can replace the whole expression.
  if(!xz_operator.empty())
    synthesized.set(veval::sva::sourceXzOperator, irep_idt{xz_operator});
  return synthesized;
}

/*******************************************************************\

Function: verilog_synthesist::synth_expr_rec

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

// The shared frontend gives each assertion attempt its own local identifiers.
// Keep the declarations and their typed initializers with the monitor body.
exprt verilog_synthesist::synth_sva_instance(
  const sva_sequence_property_instance_exprt &instance,
  symbol_statet symbol_state)
{
  const auto &declaration = instance.declaration();
  auto body = declaration.cond();
  if(declaration.local_declarations().empty())
    return synth_expr(std::move(body), symbol_state);

  const auto prefix = id2string(instance.symbol().get_identifier()) + '.';
  std::map<irep_idt, exprt> locals, initializers;
  bool has_initializer = false;
  for(const auto &decl : declaration.local_declarations())
    for(const auto &d : decl.declarators())
      has_initializer |= d.has_value();

  const bool sequence = instance.symbol().type().id() == ID_verilog_sva_named_sequence;
  if(sequence || has_initializer)
  {
    // A sequence carries its declaration items on the sequence itself.
    // A property samples them on the antecedent of an overlapped implication.
    const auto &outer = to_binary_expr(body);
    const auto &items = sequence ? outer : to_binary_expr(outer.lhs());
    CHECK_RETURN(items.id() == ID_sva_sequence_match_items);
    for(const auto &item : items.rhs().operands())
    {
      const auto &assignment = to_binary_expr(item);
      const auto name = assignment.lhs().get(ID_base_name);
      locals.emplace(name, assignment.lhs());
      initializers.emplace(name, assignment.rhs());
    }
    body = exprt{sequence ? outer.lhs() : outer.rhs()};
  }

  body.visit_pre([&](const exprt &node) {
    if(node.id() == ID_sva_local)
    {
      const auto name = node.get(ID_base_name);
      const auto scope = prefix + id2string(name) + "::";
      if(node.get_string(ID_identifier).compare(0, scope.size(), scope) == 0)
        locals.emplace(name, node);
    }
  });

  exprt declarations{"#veval_sva_declarations"};
  for(const auto &decl : declaration.local_declarations())
    for(const auto &d : decl.declarators())
    {
      const auto name = d.base_name();
      const auto scoped = prefix + id2string(name);
      auto it = locals.find(name);
      if(it == locals.end())
      {
        exprt unused{ID_sva_local, ns.lookup(scoped).type};
        unused.set(ID_identifier, scoped + "::unused" + std::to_string(unused_sva_local++));
        unused.set(ID_base_name, name);
        it = locals.emplace(name, std::move(unused)).first;
      }
      const auto init = initializers.find(name);
      declarations.add_to_operands(exprt{
        "#veval_sva_declaration", typet{},
        {it->second, init == initializers.end() ? nil_exprt{} : init->second}});
    }
  const auto type = body.type();
  return synth_expr(exprt{"#veval_sva_locals", type, {std::move(body), std::move(declarations)}},
                    symbol_state);
}

exprt verilog_synthesist::synth_expr_rec(exprt expr, symbol_statet symbol_state)
{
  if(expr.id() == ID_sva_local)
  {
    symbol_exprt local{expr.get(ID_identifier), expr.type()};
    local.set("#veval_sva_local", true);
    local.set("#veval_sva_local_name", expr.get(ID_base_name));
    return local;
  }
  if(expr.id() == ID_sva_sequence_match_items)
  {
    auto &items = to_binary_expr(expr).rhs();
    for(auto &item : items.operands()) item.id("#veval_sva_assign");
    expr.id("#veval_sva_match");
  }
  if(expr.id() == ID_symbol && expr.get_bool("#veval_sva_local"))
    return expr;
  if(expr.id() == ID_function_call)
  {
    return expand_function_call(to_function_call_expr(expr), symbol_state);
  }
  else if(expr.id() == ID_sva_sequence_property_instance)
  {
    return synth_sva_instance(to_sva_sequence_property_instance_expr(expr), symbol_state);
  }
  else if(expr.id() == ID_hierarchical_identifier)
  {
    return expand_hierarchical_identifier(
      to_hierarchical_identifier_expr(std::move(expr)), symbol_state);
  }

  // Read before writing: the mutable operand accessor detaches an entire
  // shared node, even at a leaf or when every recursive result is unchanged.
  // Preserve those nodes and detach only the parents of actual rewrites.
  for(std::size_t i = 0; i < static_cast<const exprt &>(expr).operands().size();
      ++i)
  {
    auto rewritten = synth_expr_rec(
        static_cast<const exprt &>(expr).operands()[i], symbol_state);
    if(&rewritten.read() !=
       &static_cast<const exprt &>(expr).operands()[i].read())
      expr.operands()[i] = std::move(rewritten);
  }

  if(expr.id()==ID_symbol)
  {
    const symbolt &symbol=ns.lookup(to_symbol_expr(expr));

    if(symbol.is_macro)
    {
      // substitute
      assert(symbol.value.is_not_nil());

      // These aren't lowered yet.
      return synth_expr(symbol.value, symbol_state);
    }
    else
    {
      switch(symbol_state)
      {
      case symbol_statet::SYMBOL:
        return expr; // leave as is

      case symbol_statet::CURRENT:
        return current_value(symbol);

      case symbol_statet::FINAL:
        return final_value(symbol);

      case symbol_statet::NONE:
        throw errort().with_location(expr.source_location())
          << "symbols not allowed here";
      }

      UNREACHABLE;
    }
  }
  else if(expr.id() == ID_typecast)
  {
    // We do some simplification
    if(to_typecast_expr(static_cast<const exprt &>(expr)).op().type().id() ==
       ID_integer)
      expr = simplify_expr(expr, ns);
    return expr;
  }
  else
    return expr; // leave as is

  UNREACHABLE;
}

// 1800-2017 16.12.2 Sequence property
// Sequences are by default _weak_ when used in assert property
// or assume property, and are _strong_ when used in cover property.
// This flips when below the SVA not operator.
void verilog_synthesist::set_default_sequence_semantics(
  exprt &expr,
  sva_sequence_semanticst semantics)
{
  if(expr.id() == ID_sva_sequence_property)
  {
    // apply
    if(semantics == sva_sequence_semanticst::WEAK)
      expr.id(ID_sva_implicit_weak);
    else
      expr.id(ID_sva_implicit_strong);
  }
  else if(expr.id() == ID_sva_not)
  {
    // flip
    semantics = semantics == sva_sequence_semanticst::WEAK
                  ? sva_sequence_semanticst::STRONG
                  : sva_sequence_semanticst::WEAK;

    set_default_sequence_semantics(to_sva_not_expr(expr).op(), semantics);
  }
  else
  {
    for(auto &op : expr.operands())
      set_default_sequence_semantics(op, semantics);
  }
}

/*******************************************************************\

Function: verilog_synthesist::synthesis_constant

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<mp_integer>
verilog_synthesist::synthesis_constant(const exprt &expr)
{
  exprt synthesised = synth_expr(expr, symbol_statet::CURRENT);

  exprt simplified = simplify_expr(synthesised, ns);

  if(!simplified.is_constant())
    return {};

  if(simplified.type().id() == ID_bool)
    return simplified.is_true() ? 1 : 0;

  auto number = numeric_cast<mp_integer>(to_constant_expr(simplified));
  if(!number.has_value())
    DATA_INVARIANT_WITH_DIAGNOSTICS(
      false,
      "synthesis_constant expects a numerical type",
      simplified.pretty());

  return number.value();
}

/*******************************************************************\

Function: verilog_synthesist::synth_lhs_expr

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_synthesist::synth_lhs_expr(exprt expr)
{
  // case-split on possible expressions on the LHS of an assignment
  if(expr.id() == ID_symbol)
  {
    return expr; // leave as is
  }
  else if(expr.id() == ID_concatenation)
  {
    for(auto &op : expr.operands())
      op = synth_lhs_expr(op);

    return expr;
  }
  else if(expr.id() == ID_verilog_non_indexed_part_select)
  {
    auto &part_select = to_verilog_non_indexed_part_select_expr(expr);
    part_select.src() = synth_lhs_expr(part_select.src());
    // The indices are expected to be constants.
    return expr;
  }
  else if(
    expr.id() == ID_verilog_indexed_part_select_plus ||
    expr.id() == ID_verilog_indexed_part_select_minus)
  {
    auto &part_select = to_verilog_indexed_part_select_plus_or_minus_expr(expr);
    part_select.src() = synth_lhs_expr(part_select.src());
    // The index need not be a constant, and is _not_ an lhs.
    part_select.index() =
      synth_expr(part_select.index(), symbol_statet::CURRENT);
    return expr;
  }
  else if(expr.id() == ID_index)
  {
    auto &index_expr = to_index_expr(expr);
    // The array is an 'lhs' but the index is not.
    index_expr.array() = synth_lhs_expr(index_expr.array());
    index_expr.index() = synth_expr(index_expr.index(), symbol_statet::CURRENT);
    return expr;
  }
  else if(expr.id() == ID_extractbit)
  {
    auto &extractbit_expr = to_extractbit_expr(expr);
    // The vector is an 'lhs' but the bit index is not.
    extractbit_expr.src() = synth_lhs_expr(extractbit_expr.src());
    extractbit_expr.index() =
      synth_expr(extractbit_expr.index(), symbol_statet::CURRENT);
    return expr;
  }
  else if(expr.id() == ID_verilog_bit_select)
  {
    // Lower each selector after its base has been synthesized as an lvalue.
    // Read lowering of the entire tree would replace an inner mem[a] by
    // if(in_range, mem[a], default), which is no longer an assignment target.
    auto &select = to_verilog_bit_select_expr(expr);
    select.src() = synth_lhs_expr(select.src());
    select.index() = synth_expr(select.index(), symbol_statet::CURRENT);
    if(select.src().type().id() != ID_array)
    {
      // The position mapping narrows the index; guard the write with the
      // original index, as for unpacked arrays (out of range: no write).
      auto index = select.index();
      if(is_aval_bval(index.type()))
        index = typecast_exprt{aval(index), aval_bval_underlying(index.type())};
      const auto offset = to_verilog_vector_type(select.src().type()).offset();
      const auto in_range = index_in_range(
        index, offset, offset + verilog_bits(select.src().type()) - 1);
      auto lhs = verilog_lower_bit_select_lvalue(std::move(expr));
      if(in_range.has_value())
        lhs.set("#veval_write_in_range", *in_range);
      return lhs;
    }
    auto lowered = verilog_lowering_node(expr);
    if(select.src().type().id() == ID_array &&
       to_verilog_array_type(select.src().type()).is_unpacked() &&
       lowered.id() != ID_index)
    {
      if(lowered.id() == ID_if)
      {
        const auto &guarded = to_if_expr(lowered);
        auto lhs = guarded.true_case();
        lhs.set("#veval_write_in_range", guarded.cond());
        return lhs;
      }
      // A statically out-of-range read has folded to the element default.
      const auto &array = to_verilog_array_type(select.src().type());
      auto lhs = index_exprt{
        select.src(), from_integer(0, array.index_type()), array.element_type()};
      lhs.set("#veval_write_in_range", false_exprt{});
      return lhs;
    }
    return lowered;
  }
  else if(expr.id() == ID_member)
  {
    auto &member_expr = to_member_expr(expr);
    member_expr.struct_op() = synth_lhs_expr(member_expr.struct_op());
    return expr;
  }
  else if(expr.id() == ID_hierarchical_identifier)
  {
    auto result = expand_hierarchical_identifier(
      to_hierarchical_identifier_expr(std::move(expr)), symbol_statet::CURRENT);
    if(result.id() == ID_symbol)
      local_symbols.insert(to_symbol_expr(result).identifier());
    return result;
  }
  else if(expr.id() == ID_typecast)
  {
    auto &typecast_expr = to_typecast_expr(expr);
    typecast_expr.op() = synth_lhs_expr(typecast_expr.op());
    return expr;
  }
  else
  {
    DATA_INVARIANT_WITH_DIAGNOSTICS(
      false, "unexpected lhs during synthesis", expr.pretty());
  }
}

/*******************************************************************\

Function: verilog_synthesist::value_mapt::guarded_expr

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_synthesist::value_mapt::guarded_expr(exprt expr) const
{
  if(guard.empty())
    return expr;
  else
    return implies_exprt{conjunction(guard), std::move(expr)};
}

/*******************************************************************\

Function: verilog_synthesist::function_locality

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::function_locality(const symbolt &function_symbol)
{
  // Preserve the exact prefix rule without scanning the entire chip for
  // every function call. Synthesis only inserts symbols in replace_by_wire;
  // that path also maintains this index, including across nested modules.
  if(!symbol_names->initialized)
  {
    for(const auto &symbol : symbol_table.symbols)
      symbol_names->names.insert(symbol.first);
    symbol_names->initialized = true;
  }
  auto prefix = id2string(function_symbol.name) + '.';
  for(auto it = symbol_names->names.lower_bound(irep_idt{prefix});
      it != symbol_names->names.end() && it->starts_with(prefix);
      ++it)
  {
    assignments[*it].is_cycle_local = true;
  }
}

/*******************************************************************\

Function: verilog_synthesist::expand_function_call

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::validate_sva_function(const symbolt &function,
                                               std::set<irep_idt> &active)
{
  if(pure_sva_checked.count(function.name))
    return;
  auto refuse = [&](const std::string &why)
  {
    throw errort().with_location(function.location)
        << "SVA function " << function.base_name << ": " << why;
  };
  if(function.type.id() != ID_code ||
     to_code_type(function.type).return_type() == empty_typet())
    refuse("tasks are not pure expressions");
  if(function.type.get(ID_verilog_lifetime) != ID_automatic)
    refuse("requires automatic lifetime");
  if(function.type.get_bool("verilog_has_static_locals"))
    refuse("static local state is not a pure expression");
  if(!active.insert(function.name).second)
    refuse("recursive calls are not supported");
  for(const auto &parameter : to_code_type(function.type).parameters())
    if(parameter.get_bool(ID_output))
      refuse("output/inout arguments have side effects");
  const auto prefix = id2string(function.name) + '.';
  std::function<void(const exprt &)> inspect = [&](const exprt &expression)
  {
    if(expression.id() == ID_hierarchical_identifier)
      refuse("reads a hierarchical name");
    if(expression.id() == ID_symbol)
    {
      const auto &symbol = ns.lookup(to_symbol_expr(expression));
      if(symbol.type.id() == ID_code)
        validate_sva_function(symbol, active);
      else if(id2string(symbol.name).compare(0, prefix.size(), prefix) != 0)
        refuse("reads or writes non-local name " + id2string(symbol.name));
    }
    if(expression.id() == ID_verilog_non_blocking_assign ||
       expression.id() == ID_event_guard || expression.id() == ID_delay ||
       expression.id() == ID_forever || expression.id() == ID_force ||
       expression.id() == ID_release)
      refuse("statement has timing or side effects: " + expression.id_string());
    for(const auto &operand : expression.operands())
      inspect(operand);
  };
  inspect(function.value);
  active.erase(function.name);
  pure_sva_checked.insert(function.name);
}

exprt verilog_synthesist::expand_function_call(const function_call_exprt &call,
                                               symbol_statet symbol_state,
                                               bool isolated_pure_frame)
{
  // Is it a 'system function call'?
  if(call.is_system_function_call())
  {
    auto base_name = to_verilog_identifier_expr(call.function()).base_name();
    if(pure_sva_depth &&
       (base_name == "$ND" || base_name == "$value$plusargs" ||
        base_name == "$test$plusargs" || base_name == "$past" ||
        base_name == "$stable" || base_name == "$rose" ||
        base_name == "$fell" || base_name == "$changed"))
      throw errort().with_location(call.source_location())
          << "SVA pure function uses stateful system call " << base_name;
    if(base_name == "$ND")
    {
      std::string identifier =
        id2string(module) + "::nondet::" + std::to_string(nondet_count++);

      auto arguments = call.arguments();
      exprt select_one(
        ID_constraint_select_one, call.type(), std::move(arguments));
      select_one.set(ID_identifier, identifier);
      return select_one.with_source_location(call);
    }
    else if(base_name == "$past")
    {
      auto what = synth_expr_rec(call.arguments()[0], symbol_state);
      auto ticks = call.arguments().size() < 2
                     ? from_integer(1, integer_typet())
                     : call.arguments()[1];
      verilog_past_exprt past{what, ticks};
      // veval: the gate and clock arguments are not modelled. Mark the
      // expression so that a consumer can refuse it rather than check the
      // ungated .
      if(call.arguments().size() > 2)
        past.set("#veval_dropped_sampling_arguments", true);
      return past.with_source_location(call);
    }
    else if(
      base_name == "$stable" || base_name == "$rose" || base_name == "$fell" ||
      base_name == "$changed")
    {
      DATA_INVARIANT(call.arguments().size() >= 1, "must have argument");
      auto what = synth_expr_rec(call.arguments()[0], symbol_state);
      auto past = verilog_past_exprt{what, from_integer(1, integer_typet())}
                    .with_source_location(call);
      // veval: an explicit clocking argument is not modelled; see .
      if(call.arguments().size() > 1)
        past.set("#veval_dropped_sampling_arguments", true);

      auto lsb = [](exprt expr) {
        return extractbit_exprt{
          std::move(expr), from_integer(0, integer_typet{})};
      };

      if(base_name == "$stable")
        return equal_exprt{what, past};
      else if(base_name == "$changed")
        return notequal_exprt{what, past};
      else if(base_name == "$rose")
        return and_exprt{not_exprt{lsb(past)}, lsb(what)};
      else if(base_name == "$fell")
        return and_exprt{lsb(past), not_exprt{lsb(what)}};
      else
        DATA_INVARIANT(false, "all cases covered");
    }
    else if(base_name == "$countones")
    {
      // lower to popcount
      DATA_INVARIANT(
        call.arguments().size() == 1, "$countones must have one argument");
      auto what = synth_expr(call.arguments()[0], symbol_state); // rec. call
      return popcount_exprt{what, call.type()};
    }
    else if(base_name == "$value$plusargs")
    {
      // IEEE 1800-2017 section 21.6
      // Return 0, indicating plusarg not found, keeping the default.
      return from_integer(0, call.type()).with_source_location(call);
    }
    else if(base_name == "$test$plusargs")
    {
      // IEEE 1800-2017 section 21.6
      // Return 0, indicating plusarg not found.
      return from_integer(0, call.type()).with_source_location(call);
    }
    else
    {
      // Attempt to constant fold.
      elaborated_verilog_expressiont verilog_typecheck_expr(
        standard, false, ns, get_message_handler());
      auto result =
        verilog_typecheck_expr.elaborate_constant_system_function_call(call);
      if(!result.is_constant())
      {
        throw errort().with_location(call.source_location())
          << "cannot synthesise system function " << to_string(call.function());
      }

      return result;
    }
  }

  // check some restrictions
  if(construct == constructt::OTHER || (pure_sva_depth && !isolated_pure_frame))
  {
    const auto &function_symbol = ns.lookup(to_symbol_expr(call.function()));
    std::set<irep_idt> active;
    validate_sva_function(function_symbol, active);
    auto prepared = call;
    for(auto &argument : prepared.arguments())
      argument = synth_expr_rec(argument, symbol_state);
    value_mapt temporary;
    auto *old_values = value_map;
    const auto old_construct = construct;
    value_map = &temporary;
    construct = constructt::ALWAYS_COMB;
    const bool outermost = pure_sva_depth++ == 0;
    if(outermost)
    {
      pure_sva_steps = 0;
      pure_sva_simplified.clear();
    }
    try
    {
      // A pure callee cannot modify its caller's locals. Keeping a separate
      // value map also prevents every callee return/branch from merging all
      // accumulated caller temporaries (large numerical reference functions).
      auto result =
          expand_function_call(prepared, symbol_statet::CURRENT, true);
      if(outermost)
        result = compact_sva_function(result);
      --pure_sva_depth;
      value_map = old_values;
      construct = old_construct;
      return result;
    }
    catch(const errort &error)
    {
      --pure_sva_depth;
      value_map = old_values;
      construct = old_construct;
      throw errort().with_location(call.source_location())
          << "SVA function " << function_symbol.base_name << ": "
          << error.what();
    }
    catch(...)
    {
      --pure_sva_depth;
      value_map = old_values;
      construct = old_construct;
      throw;
    }
  }

  // this is essentially inlined
  const symbol_exprt &function=to_symbol_expr(call.function());

  const symbolt &symbol=ns.lookup(function);

  if(symbol.type.id()!=ID_code)
  {
    throw errort().with_location(call.source_location())
      << "function call expects function argument";
  }

  const code_typet &code_type=to_code_type(symbol.type);

  if(code_type.return_type()==empty_typet())
  {
    throw errort().with_location(call.source_location())
      << "function call cannot call task";
  }

  // preserve the previous call frame, if any
  auto old_tf_frame = tf_frame;

  // remember the guard
  auto entry_guard = value_map->guard;

  // create a fresh call frame
  tf_frame = tf_framet{};

  const symbolt &return_symbol =
    ns.lookup(id2string(symbol.name) + "." + id2string(symbol.base_name));

  tf_frame.value().return_value = return_symbol.symbol_expr();

  const code_typet::parameterst &parameters=
    code_type.parameters();

  const exprt::operandst &actuals=
    call.op1().operands();

  if(parameters.size()!=actuals.size())
  {
    throw errort().with_location(call.source_location())
      << "wrong number of arguments";
  }

  // preserve locality of function-local variables
  function_locality(symbol);

  // do assignments to function parameters
  for(unsigned i=0; i<parameters.size(); i++)
  {
    const symbolt &a_symbol=ns.lookup(parameters[i].get_identifier());
    if(pure_sva_depth && isolated_pure_frame)
    {
      // The caller already synthesized these typed actuals. Passing a shared
      // numerical expression through synth_expr again would recursively copy
      // it into a tree at every nested call boundary.
      assignment_rec(a_symbol.symbol_expr(), actuals[i], true);
      continue;
    }
    verilog_blocking_assignt assignment{
      a_symbol.symbol_expr().with_source_location(call), actuals[i]};
    assignment.add_source_location()=call.source_location();
    synth_statement(assignment);
  }

  for(auto &statement : symbol.value.operands())
    synth_statement(to_verilog_statement(statement));

  // merge in edges from 'return' statements, if any
  if(!pure_sva_depth)
    for(auto &state : tf_frame.value().return_statement_states)
    {
      auto guard_expr = conjunction(state.guard);
      merge(guard_expr, state.current, value_map->current, false,
            value_map->current);
      merge(guard_expr, state.final, value_map->final, true, value_map->final);
    }

  // replace function call by return value symbol
  auto result = synth_expr(return_symbol.symbol_expr(), symbol_statet::CURRENT);
  if(pure_sva_depth)
  {
    // Only the return value escapes a pure function. Earlier executed returns
    // take priority over later statements, including an unconditional fallback
    // after a conditional return. Merging in forward order would overwrite it.
    const auto &states = tf_frame.value().return_statement_states;
    for(auto state = states.rbegin(); state != states.rend(); ++state)
      result = simplify_sva_expression(if_exprt{
          conjunction(state->guard),
          current_value(state->current, return_symbol, false), result});
    result = remove_overwritten_sva_bits(result);
    const auto local_prefix = id2string(symbol.name) + '.';
    std::set<const void *> visited;
    std::function<void(const exprt &)> check = [&](const exprt &expression)
    {
      if(!visited.insert(&expression.get_sub()).second)
        return;
      if(expression.id() == ID_symbol &&
         id2string(to_symbol_expr(expression).identifier())
                 .compare(0, local_prefix.size(), local_prefix) == 0)
        throw errort().with_location(call.source_location())
            << "SVA function " << symbol.base_name
            << ": reads an uninitialized local or return value";
      for(const auto &operand : expression.operands())
        check(operand);
    };
    check(result);
  }

  // restore the previous task/function frame
  tf_frame = old_tf_frame;
  value_map->guard = entry_guard;

  // do assignments to output parameters
  for(unsigned i = 0; i < parameters.size(); i++)
  {
    const symbolt &a_symbol = ns.lookup(parameters[i].get_identifier());
    if(parameters[i].get_bool(ID_output))
    {
      verilog_blocking_assignt assignment{actuals[i], a_symbol.symbol_expr()};
      assignment.add_source_location() = call.source_location();
      synth_statement(assignment);
    }
  }

  return result;
}

/*******************************************************************\

Function: verilog_synthesist::expand_hierarchical_identifier

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_synthesist::expand_hierarchical_identifier(
  hierarchical_identifier_exprt expr,
  symbol_statet symbol_state)
{
  expr.lhs() = synth_expr(expr.lhs(), symbol_state);

  if(expr.lhs().id() != ID_symbol)
  {
    throw errort().with_location(expr.source_location())
      << "synthesis expected symbol on lhs of `.'";
  }

  if(expr.lhs().type().id() != ID_verilog_module_instance)
  {
    throw errort().with_location(expr.source_location())
      << "synthesis expected module instance on lhs of `.', but got `"
      << to_string(expr.lhs().type()) << '\'';
  }

  const irep_idt &lhs_identifier = to_symbol_expr(expr.lhs()).identifier();

  // rhs
  const irep_idt &rhs_base_name = expr.rhs().base_name();

  // just patch together

  irep_idt full_identifier =
    id2string(lhs_identifier) + '.' + id2string(rhs_base_name);

  // The identifier might be a macro, e.g., a parameter of the
  // module instance. If so, substitute.
  // Note: the instance copy may not yet be in symbol table,
  // as the inst module item may be later.
  // The type checker already checked that it's fine.
  const symbolt *symbol;
  if(!ns.lookup(full_identifier, symbol) && symbol->is_macro)
  {
    DATA_INVARIANT(symbol->value.is_not_nil(), "macro must have value");

    // These aren't lowered yet.
    return synth_expr(symbol->value, symbol_state);
  }

  symbol_exprt new_symbol{full_identifier, expr.type()};
  new_symbol.add_source_location()=expr.source_location();
  return std::move(new_symbol);
}

/*******************************************************************\

Function: verilog_synthesist::assignment_rec

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::assignment_rec(
  const exprt &lhs, // synth_lhs_expr applied
  const exprt &rhs, // synth_expr applied
  bool blocking)
{
  if(lhs.id() == ID_concatenation) // split it up
  {
    // TODO: split it up more intelligently;
    // bit-wise is wasteful.
    mp_integer offset = 0;

    // do it from right to left

    for(exprt::operandst::const_reverse_iterator
        it=lhs.operands().rbegin();
        it!=lhs.operands().rend();
        it++)
    {
      auto offset_constant = from_integer(offset, natural_typet{});

      if(it->type().id()==ID_bool)
      {
        exprt bit_extract = extractbit_exprt{rhs, offset_constant};
        ++offset;

        assignment_rec(*it, bit_extract, blocking);
      }
      else if(it->type().id()==ID_signedbv ||
              it->type().id()==ID_unsignedbv)
      {
        extractbits_exprt bit_extract(rhs, offset_constant, it->type());

        assignment_rec(*it, bit_extract, blocking);

        auto width = get_width(it->type());
        offset+=width;
      }
      else
      {
        throw errort().with_location(it->source_location())
          << "assignment to type `" << to_string(it->type())
          << "' not supported";
      }
    }

    return;
  }

  // get identifier
  const symbolt &symbol=assignment_symbol(lhs);

  record_driver(symbol, lhs, false);

  if(symbol.type.id()==ID_verilog_realtime)
  {
    // we silently ignore these
    return;
  }

  if(!symbol.is_lvalue && demoted_to_wire.find(symbol.name) == demoted_to_wire.end())
  {
    throw errort().with_location(lhs.source_location())
      << "assignment to non-variable";
  }

  // Ensure the symbol is in local_symbols so that synth_assignments
  // processes it. This is needed for imported package variables.
  local_symbols.insert(symbol.name);

  if(construct==constructt::ALWAYS &&
     event_guard==event_guardt::NONE)
  {
    throw errort().with_location(lhs.source_location())
      << "assignment in 'always' context without event guard";
  }

  if(construct == constructt::ALWAYS_FF && event_guard == event_guardt::NONE)
  {
    throw errort().with_location(lhs.source_location())
      << "assignment in 'always_ff' context without event guard";
  }

  {
    event_guardt new_type;

    if(construct == constructt::INITIAL)
      new_type=event_guardt::CLOCK;
    else if(construct == constructt::ALWAYS_COMB)
      new_type = event_guardt::COMBINATIONAL;
    else
      new_type = event_guard;

    assignmentt &assignment=assignments[symbol.name];

    if(assignment.is_cycle_local)
    {
    }
    else
    {
      if(assignment.type == event_guardt::NONE)
        assignment.type = new_type;
      else if(assignment.type != new_type)
      {
        // 1800-2017 6.5 makes each ELEMENT of an unpacked array its own
        // variable, so driving a[0] continuously and a[1:N] from an
        // always_ff is legal and common -- a shift register with its head
        // tied to an input. This model keeps one assignment kind per
        // symbol, so it cannot express that, and the refusal is then a
        // limitation here rather than a defect in the design. Say so:
        // otherwise the message sends a reader hunting for a bug that is
        // not there.
        std::string note;

        if(symbol.type.id() == ID_array &&
           symbol.type.get(ID_C_verilog_type) == ID_verilog_unpacked_array)
        {
          note = ". Note that the elements of an unpacked array are separate "
                 "variables (1800-2017 6.5), so this is legal if the two "
                 "drivers touch different elements; this model tracks one "
                 "assignment kind per symbol and cannot tell them apart";
        }

        throw errort().with_location(lhs.source_location())
          << "conflicting assignment types for `" << symbol.base_name
          << "' (new: " << as_string(new_type)
          << ", old: " << as_string(assignment.type) << ")" << note;
      }

      auto &data =
        construct == constructt::INITIAL ? assignment.init : assignment.next;
      if(register_ram_word_write(symbol, lhs, blocking, data))
        data.assigned_current.emplace_back();
      else
      {
        membert member;
        assignment_member_rec(lhs, member, data);
      }
    }
  }

  {
    assert(value_map!=NULL);

    auto new_value = assignment_rec(lhs, rhs); // start of recursion

    if(new_value.is_not_nil())
    {
      // Inlining erases the receiving variable, but its width boundary must
      // remain when printing the expression back to SVA. For example, the
      // four-bit temporary in t = a + b; result = t * 3 must still wrap before
      // multiplication widens it. This annotation is printer-only; the typed
      // expression already has the correct bit-vector semantics.
      if(pure_sva_depth && can_cast_type<bitvector_typet>(new_value.type()))
        new_value.set("#veval_sva_assignment_boundary", true);

      // These can explode if the symbol is assigned more than once
      // and also used more than once, e.g., in a multi-dimensional array.
      // We add a fresh symbol for anything that is not trivial
      // to prevent that.
      if(!pure_sva_depth && new_value.id() != ID_symbol &&
         new_value.id() != ID_constant)
      {
        replace_by_wire(new_value, symbol);
      }

      if(blocking)
        value_map->current.assign(symbol.name, new_value);

      value_map->final.assign(symbol.name, new_value);
    }
  }
}

/*******************************************************************\

Function: verilog_synthesist::assignment_rec

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_synthesist::assignment_rec(
  const exprt &lhs, // synth_lhs_expr applied
  const exprt &rhs) // synth_expr applied
{
  if(lhs.id()==ID_symbol)
  {
    return rhs;
  }
  else if(lhs.id()==ID_index ||
          lhs.id()==ID_extractbit)
  {
    if(lhs.operands().size()!=2)
    {
      throw errort() << "index takes two operands";
    }

    const exprt &lhs_array = to_binary_expr(lhs).op0();
    const exprt &lhs_index = to_binary_expr(lhs).op1();

    // turn
    //   a[i]=e
    // into
    //   a'==a WITH [i:=e]

    with_exprt new_rhs(lhs_array, lhs_index, rhs);

    // do the array
    new_rhs.old() = synth_expr(new_rhs.old(), symbol_statet::FINAL);

    const auto &guard = static_cast<const exprt &>(lhs.find("#veval_write_in_range"));
    if(guard.is_not_nil())
      return assignment_rec(lhs_array, if_exprt{guard, new_rhs, new_rhs.old()});
    return assignment_rec(lhs_array, new_rhs); // recursive call
  }
  else if(lhs.id() == ID_verilog_non_indexed_part_select)
  {
    // we flatten n-bit part select into n times extractbit
    auto &part_select = to_verilog_non_indexed_part_select_expr(lhs);

    const exprt &lhs_src = part_select.src();
    const exprt &lhs_msb = part_select.msb();
    const exprt &lhs_lsb = part_select.lsb();

    mp_integer from, to;

    if(to_integer_non_constant(lhs_msb, to))
    {
      throw errort().with_location(lhs_msb.source_location())
        << "failed to convert range";
    }

    if(to_integer_non_constant(lhs_lsb, from))
    {
      throw errort().with_location(lhs_lsb.source_location())
        << "failed to convert range";
    }

    if(from > to)
      std::swap(from, to);

    // redundant?
    if(from == 0 && to == get_width(lhs_src.type()) - 1)
    {
      return assignment_rec(lhs_src, rhs); // recursive call
    }

    // turn
    //   a[i]=e
    // into
    //   a'==a WITH [from:=e[0]] ... WITH [to:=e[to-from]]

    // synthesise 'a'
    auto new_rhs = synth_expr(lhs_src, symbol_statet::FINAL);
    const auto rhs_width = get_width(lhs_src.type());

    // We drop bits that are out of bounds
    auto from_in_range = std::max(mp_integer{0}, from);
    auto to_in_range = std::min(rhs_width - 1, to);

    // add the WITH expressions for the indexes in the range
    for(mp_integer i = from_in_range; i <= to_in_range; ++i)
    {
      exprt offset = from_integer(i - from, integer_typet{});
      exprt rhs_extractbit = extractbit_exprt{rhs, std::move(offset)};
      exprt count = from_integer(i, integer_typet{});
      new_rhs = with_exprt{
        std::move(new_rhs), std::move(count), std::move(rhs_extractbit)};
    }

    return assignment_rec(lhs_src, new_rhs); // recrusive call
  }
  else if(
    lhs.id() == ID_verilog_indexed_part_select_plus ||
    lhs.id() == ID_verilog_indexed_part_select_minus)
  {
    // we flatten n-bit part select into n times extractbit
    auto &part_select = to_verilog_indexed_part_select_plus_or_minus_expr(lhs);

    const exprt &lhs_src = part_select.src();
    const exprt &lhs_index = part_select.index();
    const exprt &lhs_width = part_select.width();

    auto index_opt = synthesis_constant(lhs_index);

    if(!index_opt.has_value())
    {
      throw errort().with_location(lhs_index.source_location())
        << "failed to convert part select index";
    }

    auto width_opt = synthesis_constant(lhs_width);

    if(!width_opt.has_value())
    {
      throw errort().with_location(lhs_width.source_location())
        << "failed to convert part select width";
    }

    mp_integer index = *index_opt, width = *width_opt;

    // turn
    //   a[i +: w]=e  (selects bits i to i+w-1)
    //   a[i -: w]=e  (selects bits i-w+1 to i)
    // into
    //   a'==a WITH [lo:=e[0]] ... WITH [lo+w-1:=e[w-1]]

    mp_integer lo, hi;

    if(lhs.id() == ID_verilog_indexed_part_select_plus)
    {
      lo = index;
      hi = index + width - 1;
    }
    else // ID_verilog_indexed_part_select_minus
    {
      lo = index - width + 1;
      hi = index;
    }

    // start with 'a'
    auto new_rhs = synth_expr(lhs_src, symbol_statet::FINAL);
    const auto rhs_width = get_width(lhs_src.type());

    // We drop bits that are out of bounds
    auto from_in_range = std::max(mp_integer{0}, lo);
    auto to_in_range = std::min(rhs_width - 1, hi);

    // now add the indexes in the range
    for(mp_integer i = from_in_range; i <= to_in_range; ++i)
    {
      exprt offset = from_integer(i - lo, integer_typet{});
      exprt rhs_extractbit = extractbit_exprt{rhs, std::move(offset)};
      exprt count = from_integer(i, integer_typet{});
      new_rhs = with_exprt{
        std::move(new_rhs), std::move(count), std::move(rhs_extractbit)};
    }

    return assignment_rec(lhs_src, new_rhs); // recursive call
  }
  else if(lhs.id() == ID_member)
  {
    const auto &member_expr = to_member_expr(lhs);
    const exprt &lhs_compound = member_expr.struct_op();
    auto component_name = member_expr.get_component_name();

    if(
      lhs_compound.type().id() == ID_struct ||
      lhs_compound.type().id() == ID_union)
    {
      // turn
      //   s.m=e
      // into
      //   s'==s WITH [m:=e]
      auto synth_compound = synth_expr(lhs_compound, symbol_statet::FINAL);

      with_exprt new_rhs{
        synth_compound, member_designatort{component_name}, rhs};

      // recursive call
      return assignment_rec(lhs_compound, new_rhs); // recursive call
    }
    else
    {
      throw errort() << "unexpected member lhs: " << lhs_compound.type().id();
    }
  }
  else if(lhs.id() == ID_typecast)
  {
    // The cast is assumed to be a reinterpret cast.
    // (T)lhs = rhs
    auto &typecast_expr = to_typecast_expr(lhs);

    // note that the LHS is not yet fully synthesised; we will need to lower
    // the typecast
    auto new_rhs = typecast_exprt{rhs, typecast_expr.op().type()};

    auto new_rhs_lowered = verilog_lowering_cast(new_rhs);

    return assignment_rec(typecast_expr.op(), new_rhs_lowered);
  }
  else
  {
    throw errort() << "unexpected lhs: " << lhs.id();
  }
}

/*******************************************************************\

Function: verilog_synthesist::replace_by_wire
  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::replace_by_wire(
  exprt &what,
  const symbolt &base)
{
  PRECONDITION(what.is_not_nil());

  symbolt new_symbol;
  const symbolt *existing;

  do
  {
    unsigned c=temporary_counter++;
    new_symbol.name=id2string(base.name)+"_aux"+std::to_string(c);
    new_symbol.base_name=id2string(base.base_name)+"_aux"+std::to_string(c);
  }
  while(!ns.lookup(new_symbol.name, existing));

  new_symbol.type=what.type();
  new_symbol.module=base.module;
  new_symbol.mode=base.mode;
  new_symbol.location=base.location;
  new_symbol.value=nil_exprt();
  new_symbol.is_auxiliary=true;
  new_symbol.pretty_name = strip_verilog_root_prefix(new_symbol.name);

  symbol_exprt symbol_expr(new_symbol.name, new_symbol.type);

  assignmentt &assignment=assignments[new_symbol.name];
  assignment.next.value=what;
  new_wires.insert(new_symbol.name);

  if(symbol_table.add(new_symbol))
  {
    throw errort() << "failed to add replace_by_wire symbol";
  }
  if(symbol_names->initialized)
    symbol_names->names.insert(new_symbol.name);

  what=symbol_expr;
}

/*******************************************************************\

Function: verilog_synthesist::assignment_member_rec

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::assignment_member_rec(
  const exprt &lhs,
  membert &member,
  assignmentt::datat &data)
{
  if(lhs.id()==ID_symbol)
  {
    // done
    add_assignment_member(lhs, member, data);
  }
  else if(lhs.id()==ID_index ||
          lhs.id()==ID_extractbit)
  {
    if(lhs.operands().size()!=2)
    {
      throw errort() << "index takes two operands";
    }

    exprt tmp_lhs_op1 = simplify_expr(to_binary_expr(lhs).op1(), ns);

    // constant index?
    mp_integer index;
    if(to_integer_non_constant(tmp_lhs_op1, index))
    {
      // An unknown inner index covers the whole statically selected
      // outer element, not the entire variable.
      membert prefix;
      assignment_member_rec(to_binary_expr(lhs).op0(), prefix, data);
    }
    else
    {
      // do the value
      member.push_front(index);
      assignment_member_rec(to_binary_expr(lhs).op0(), member, data);
      member.pop_front();
    }
  }
  else if(lhs.id() == ID_verilog_non_indexed_part_select)
  {
    // we flatten n-bit part select into n times extractbit
    auto &part_select = to_verilog_non_indexed_part_select_expr(lhs);

    const exprt &lhs_bv = part_select.src();
    const exprt &lhs_index_one = part_select.msb();
    const exprt &lhs_index_two = part_select.lsb();

    mp_integer from, to;

    if(to_integer_non_constant(lhs_index_one, from))
    {
      throw errort().with_location(lhs_index_one.source_location())
        << "failed to convert range";
    }

    if(to_integer_non_constant(lhs_index_two, to))
    {
      throw errort().with_location(lhs_index_two.source_location())
        << "failed to convert range";
    }

    if(from>to)
      std::swap(from, to);

    member.push_front(mp_integer());

    // now add the indexes in the range
    for(mp_integer i=from; i<=to; ++i)
    {
      // do the value
      member.front()=i;
      assignment_member_rec(lhs_bv, member, data);
    }

    member.pop_front();
  }
  else if(
    lhs.id() == ID_verilog_indexed_part_select_plus ||
    lhs.id() == ID_verilog_indexed_part_select_minus)
  {
    // we flatten n-bit part select into n times extractbit
    auto &part_select = to_verilog_indexed_part_select_plus_or_minus_expr(lhs);

    const exprt &lhs_bv = part_select.src();
    const exprt &lhs_index = part_select.index();
    const exprt &lhs_width = part_select.width();

    auto index_opt = synthesis_constant(lhs_index);

    if(!index_opt.has_value())
    {
      throw errort().with_location(lhs_index.source_location())
        << "failed to convert part select index";
    }

    mp_integer index = index_opt.value(), width;

    if(to_integer_non_constant(lhs_width, width))
    {
      throw errort().with_location(lhs_width.source_location())
        << "failed to convert part select width";
    }

    member.push_front(mp_integer());

    // now add the indexes in the range
    for(mp_integer i = index; i <= index + width - 1; ++i)
    {
      // do the value
      member.front() = i;
      assignment_member_rec(lhs_bv, member, data);
    }

    member.pop_front();
  }
  else if(lhs.id() == ID_member)
  {
    add_assignment_member(lhs, member, data);
  }
  else if(lhs.id() == ID_typecast)
  {
    add_assignment_member(lhs, member, data);
  }
  else
  {
    throw errort() << "unexpected lhs: " << lhs.id();
  }
}

/*******************************************************************\

Function: verilog_synthesist::disjoint

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_synthesist::disjoint(
  const membert &a,
  const membert &b)
{
  membert::const_iterator a_it=a.begin();
  membert::const_iterator b_it=b.begin();

  while(a_it!=a.end() && b_it!=b.end())
  {
    if(*a_it!=*b_it) return true;
    a_it++, b_it++;
  }

  return false;
}

/*******************************************************************\

Function: verilog_synthesist::add_assignment_member

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::add_assignment_member(
  const exprt &lhs,
  const membert &member,
  assignmentt::datat &data)
{
  // see if we conflict with any previous assignment
  for(const auto & it : data.assigned_previous)
  {
    if(!disjoint(member, it))
    {
      // Name the symbol and both member paths. Without them the message is
      // "conflict with previous assignment" and nothing else -- no symbol,
      // no location when the source has none -- which on a generated netlist
      // of a million lines is not a diagnostic at all.
      auto path = [](const membert &m) {
        std::string result;
        for(const auto &index : m)
          result += '[' + integer2string(index) + ']';
        return result.empty() ? std::string{"(whole)"} : result;
      };

      throw errort().with_location(lhs.source_location())
        << "conflict with previous assignment to `"
        << assignment_symbol(lhs).display_name() << path(member)
        << "', already assigned at " << path(it);
    }
  }

  data.assigned_current.push_back(member);
}

/*******************************************************************\

Function: verilog_synthesist::assignment_symbol

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

const symbolt &verilog_synthesist::assignment_symbol(const exprt &lhs)
{
  const exprt *e=&lhs;

  while(1)
  {
    if(e->id()==ID_index)
    {
      if(e->operands().size()!=2)
      {
        throw errort() << "index takes two operands";
      }

      e = &to_index_expr(*e).op0();

      if(e->type().id()!=ID_array)
      {
        throw errort() << "index expects array operand";
      }
    }
    else if(e->id()==ID_extractbit)
    {
      if(e->operands().size()!=2)
      {
        throw errort() << "extractbit takes two operands";
      }

      e = &to_extractbit_expr(*e).src();
    }
    else if(e->id() == ID_verilog_bit_select)
    {
      e = &to_verilog_bit_select_expr(*e).src();
    }
    else if(e->id() == ID_verilog_non_indexed_part_select)
    {
      e = &to_verilog_non_indexed_part_select_expr(*e).src();
    }
    else if(
      e->id() == ID_verilog_indexed_part_select_plus ||
      e->id() == ID_verilog_indexed_part_select_minus)
    {
      e = &to_verilog_indexed_part_select_plus_or_minus_expr(*e).src();
    }
    else if(e->id()==ID_symbol)
    {
      // get identifier

      const irep_idt &identifier=e->get(ID_identifier);

      symbol_table_baset::symbolst::const_iterator it =
        symbol_table.symbols.find(identifier);

      if(it==symbol_table.symbols.end())
      {
        throw errort() << "assignment failed to find symbol `" << identifier
                       << '\'';
      }

      return it->second;
    }
    else if(e->id() == ID_member)
    {
      e = &to_member_expr(*e).struct_op();
    }
    else if(e->id() == ID_typecast)
    {
      e = &to_typecast_expr(*e).op();
    }
    else if(
      e->id() == ID_index || e->id() == ID_extractbit ||
      e->id() == ID_extractbits)
    {
      // A port bound to one element or slice of a signal, `.o(arr[i])`. The
      // symbol being driven is the array, so keep walking down to it; the
      // index is settled by then, since generate loops are unrolled before
      // synthesis.
      e = &e->operands().front();
    }
    else
    {
      throw errort().with_location(e->source_location())
        << "synthesis: failed to get identifier";
    }
  }
}

/*******************************************************************\

Function: verilog_synthesist::instantiate_port

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::instantiate_port(
  const module_typet::portt &port,
  const exprt &value,
  const source_locationt &source_location,
  transt &trans)
{
  // Interface ports: connect corresponding members between the
  // port's interface and the bound interface instance.
  if(port.type().id() == ID_verilog_module_instance)
  {
    if(value.id() != ID_symbol)
      return;

    auto &bound_instance_id = to_symbol_expr(value).identifier();
    auto port_prefix = id2string(port.identifier()) + ".";
    auto bound_prefix = id2string(bound_instance_id) + ".";

    for(auto &entry : symbol_table.symbols)
    {
      auto id = id2string(entry.first);
      if(
        id.size() > port_prefix.size() &&
        id.substr(0, port_prefix.size()) == port_prefix &&
        id.find('.', port_prefix.size()) == std::string::npos)
      {
        auto member_name = id.substr(port_prefix.size());
        auto bound_id = bound_prefix + member_name;

        const symbolt *bound_sym;
        if(ns.lookup(bound_id, bound_sym))
          continue;

        if(bound_sym->type.id() == ID_verilog_module_instance)
          continue;

        symbol_exprt port_member{entry.first, entry.second.type};
        symbol_exprt bound_member{bound_id, bound_sym->type};

        equal_exprt invar_expr{port_member, bound_member};
        trans.invar().add_to_operands(std::move(invar_expr));
      }
    }
    return;
  }

  symbol_exprt port_symbol{port.identifier(), port.type()};

  // Much like
  //   always @(*) port = value for an input, and
  //   always @(*) value = port for an output.
  // Note that the types need not match.
  exprt lhs, rhs;

  if(port.output())
  {
    lhs = value;
    rhs = typecast_exprt::conditional_cast(port_symbol, value.type());
  }
  else
  {
    lhs = port_symbol;
    rhs = typecast_exprt::conditional_cast(value, port_symbol.type());
  }

  verilog_forcet assignment{lhs, rhs};

  assignment.add_source_location() = source_location;

  verilog_event_guardt event_guard;
  event_guard.add_source_location() = source_location;
  event_guard.body() = assignment;

  verilog_always_baset always(ID_verilog_always, event_guard, source_location);
  synth_always_base(always);
}

/*******************************************************************\

Function: verilog_synthesist::instantiate_ports

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::instantiate_ports(
  const irep_idt &instance,
  const verilog_instt::instancet &inst,
  const symbolt &symbol,
  transt &trans)
{
  if(inst.connections().empty())
    return;

  auto &module_type = to_module_type(symbol.type);

  // named port connection?

  if(inst.named_port_connections())
  {
    const auto &ports = module_type.ports();
    auto port_map = module_type.port_map();

    // no requirement that all ports are connected
    for(const auto &connection : inst.connections())
    {
      if(connection.id() == ID_verilog_wildcard_port_connection)
        throw errort{}.with_location(connection.source_location())
          << "no support for wildcard port connection";

      auto &named_connection = to_verilog_named_port_connection(connection);
      auto port_it =
        port_map.find(to_symbol_expr(named_connection.port()).identifier());
      CHECK_RETURN(port_it != port_map.end());
      auto &port = port_it->second;
      const exprt &value = named_connection.value();

      if(value.is_not_nil())
      {
        instantiate_port(port, value, inst.source_location(), trans);
      }
    }

    std::set<irep_idt> connected_ports;

    for(const auto &connection : inst.connections())
    {
      auto &named_connection = to_verilog_named_port_connection(connection);
      connected_ports.insert(
        to_symbol_expr(named_connection.port()).identifier());
    }

    // unconnected inputs may be given a default value
    for(auto &port : ports)
      if(port.input())
      {
        auto identifier = port.identifier();
        if(connected_ports.find(identifier) == connected_ports.end())
        {
          auto &port_symbol = ns.lookup(identifier);
          if(port_symbol.value.is_not_nil())
            instantiate_port(
              port, port_symbol.value, inst.source_location(), trans);
        }
      }
  }
  else // just a list without names
  {
    const auto &ports = module_type.ports();

    if(inst.connections().size() != ports.size())
    {
      throw errort().with_location(inst.source_location())
        << "wrong number of ports: expected " << ports.size() << " but got "
        << inst.connections().size();
    }

    auto p_it = ports.begin();

    for(const auto &connection : inst.connections())
    {
      // 1800-2017 23.3.3.2 says
      // "If left unconnected, the port shall have the default
      // initial value corresponding to the data type."
      // Simulators don't agree on this, and we hence leave the port
      // unconstrained.
      if(connection.is_not_nil())
      {
        instantiate_port(*p_it, connection, inst.source_location(), trans);
      }

      p_it++;
    }
  }
}

/*******************************************************************\

Function: verilog_synthesist::synth_module_instance

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_module_instance(
  const verilog_instt &statement,
  transt &trans_dest)
{
  for(auto &instance : statement.instances())
  {
    const irep_idt &module_identifier = instance.module_identifier();

    // must be in symbol_table
    const symbolt &module_symbol = ns.lookup(module_identifier);

    // get the transition relation of the instantiated module
    auto trans_inst = module_symbol.value.id() == ID_trans
      ? to_trans_expr(module_symbol.value) : verilog_synthesis_indexed(
      symbol_table,
      module_identifier,
      standard,
      ignore_initial,
      initial_zero,
      get_message_handler(),
      symbol_names);

    expand_module_instance(module_symbol, trans_inst, instance, trans_dest);
  }
}

/*******************************************************************\

Function: verilog_synthesist::synth_module_instance_builtin

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_module_instance_builtin(
  const verilog_inst_builtint &module_item,
  transt &trans)
{
  const irep_idt &module = module_item.module_base_name();

  for(auto &instance : module_item.instances())
  {
    // check built-in ones
    if(module==ID_bufif0 ||
       module==ID_bufif1 ||
       module==ID_notif0 ||
       module==ID_notif1)
    {
      // add to general constraints

      exprt constraint = instance;
      constraint.id("verilog-primitive-module");
      constraint.type()=bool_typet();
      constraint.set(ID_module, module);

      assert(trans.operands().size()==3);
      trans.invar().add_to_operands(std::move(constraint));
    }
    else if(module==ID_nmos ||
            module==ID_pmos ||
            module==ID_rnmos ||
            module==ID_rpmos)
    {
      // add to general constraints

      exprt constraint = instance;
      constraint.id("verilog-primitive-module");
      constraint.type()=bool_typet();
      constraint.set(ID_module, module);

      assert(trans.operands().size()==3);
      trans.invar().add_to_operands(std::move(constraint));
    }
    else if(
      module == ID_and || module == ID_nand || module == ID_or ||
      module == ID_nor || module == ID_xor || module == ID_xnor)
    {
      // 1800-2017 28.4 and, nand, nor, or, xor, and xnor gates
      DATA_INVARIANT(
        instance.connections().size() >= 2,
        "binary primitive gates should have at least two connections");

      // One output, one or more inputs.
      auto &connections = instance.connections();
      auto &output = connections[0];

      irep_idt id = instance.type().id() == ID_bool
                      ? module
                      : irep_idt{"bit" + id2string(module)};

      exprt::operandst operands;

      // iterate over the module inputs
      for(std::size_t i = 1; i < connections.size(); i++)
      {
        operands.push_back(connections[i]);
      }

      auto op = exprt{id, instance.type(), std::move(operands)};

      equal_exprt constraint{output, op};
      trans.invar().add_to_operands(std::move(constraint));
    }
    else if(module==ID_buf)
    {
      assert(instance.connections().size() >= 2);

      for(unsigned i = 0; i < instance.connections().size() - 1; i++)
      {
        equal_exprt constraint{
          instance.connections()[i], instance.connections().back()};

        assert(trans.operands().size()==3);
        trans.invar().add_to_operands(std::move(constraint));
      }
    }
    else if(module==ID_not)
    {
      assert(instance.connections().size() >= 2);

      // May have multiple outputs. The input is the last connection.
      auto &input = instance.connections().back();
      exprt rhs;

      if(input.type().id() == ID_bool)
        rhs = not_exprt{input};
      else
        rhs = bitnot_exprt{input};

      rhs.add_source_location() = module_item.source_location();

      for(std::size_t i = 0; i < instance.connections().size() - 1; i++)
      {
        auto &lhs = instance.connections()[i];
        auto constraint = equal_exprt{lhs, rhs};
        trans.invar().add_to_operands(std::move(constraint));
      }
    }
    else if(module=="tranif0" ||
            module=="tranif1" ||
            module=="rtranif1" ||
            module=="rtranif0")
    {
      // add to general constraints

      exprt constraint = instance;
      constraint.id("verilog-primitive-module");
      constraint.type()=bool_typet();
      constraint.set(ID_module, module);

      assert(trans.operands().size()==3);
      trans.invar().add_to_operands(std::move(constraint));
    }
    else if(module=="tran"  ||
            module=="rtran")
    {
      // add to general constraints

      exprt constraint = instance;
      constraint.id("verilog-primitive-module");
      constraint.type()=bool_typet();
      constraint.set(ID_module, module);

      assert(trans.operands().size()==3);
      trans.invar().add_to_operands(std::move(constraint));
    }
    else
    {
      throw errort().with_location(module_item.source_location())
        << "do not know how to synthesize " << module;
    }
  }
}

/*******************************************************************\

Function: verilog_synthesist::find_module_symbols

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::vector<irep_idt>
verilog_synthesist::find_module_symbols(const symbolt &module_symbol) const
{
  std::vector<irep_idt> result;

  auto lower = symbol_table.symbol_module_map.lower_bound(module_symbol.module);
  auto upper = symbol_table.symbol_module_map.upper_bound(module_symbol.module);

  for(auto it = lower; it != upper; it++)
  {
    result.push_back(it->second);
  }

  return result;
}

/*******************************************************************\

Function: verilog_synthesist::expand_module_instance

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::expand_module_instance(
  const symbolt &module_symbol,
  const transt &trans_inst,
  const verilog_instt::instancet &instance,
  transt &trans_dest)
{
  construct=constructt::OTHER;

  // do the trans of the instantiated module
  for(std::size_t i = 0; i < 3; i++)
    trans_dest.operands()[i].add_to_operands(trans_inst.operands()[i]);

  instantiate_ports(instance.base_name(), instance, module_symbol, trans_dest);
}

bool verilog_synthesist::register_ram_word_write(
  const symbolt &symbol,
  const exprt &lhs,
  bool blocking,
  assignmentt::datat &data)
{
  if(ram_clock.is_nil() || event_guard != event_guardt::CLOCK)
    return false;

  if(auto current = ram_word_writes.find(symbol.name);
     current != ram_word_writes.end())
    current->second = nil_exprt{};

  if(
    blocking || !data.assigned_current.empty() || lhs.id() != ID_index ||
    to_index_expr(lhs).array().id() != ID_symbol ||
    !to_verilog_array_type(symbol.type).is_unpacked())
    return false;

  const auto &index = to_index_expr(lhs).index();
  if(numeric_cast<mp_integer>(simplify_expr(index, ns)))
    return false;

  ram_word_writes.emplace(symbol.name, index);

  const auto first = first_ram_ports.find(symbol.name);
  return first != first_ram_ports.end() && first->second.clock == ram_clock;
}

exprt verilog_synthesist::commit_ram_port(
  const symbolt &symbol,
  exprt value,
  const exprt &previous,
  const source_locationt &location)
{
  const auto update = ram_word_writes.find(symbol.name);
  if(update == ram_word_writes.end())
    return value;

  const auto base =
    previous.is_nil() ? symbol_expr(symbol, CURRENT) : previous;
  const exprt *write = &value;
  exprt::operandst guards;
  while(true)
  {
    if(write->id() == ID_symbol && new_wires.count(write->get(ID_identifier)))
      write = &assignments.at(write->get(ID_identifier)).next.value;
    else if(write->id() == ID_if)
    {
      const auto &branch = to_if_expr(*write);
      if(branch.false_case() == base)
      {
        guards.push_back(branch.cond());
        write = &branch.true_case();
      }
      else if(branch.true_case() == base)
      {
        guards.push_back(not_exprt{branch.cond()});
        write = &branch.false_case();
      }
      else
        break;
    }
    else
      break;
  }

  const auto first = first_ram_ports.find(symbol.name);
  const bool second = first != first_ram_ports.end();
  if(
    write->id() != ID_with || to_with_expr(*write).old() != base ||
    to_with_expr(*write).where() != update->second)
  {
    if(second)
      throw errort().with_location(location)
        << "conflict with previous assignment to " << symbol.display_name()
        << ": expected one guarded, nonblocking write to a RAM word";
    return value;
  }

  const auto &store = to_with_expr(*write);
  auto enable = conjunction(guards);
  if(!second)
  {
    if(previous.is_nil())
      first_ram_ports.emplace(
        symbol.name, ram_portt{ram_clock, std::move(enable), store.where()});
    return value;
  }

  // Both addresses, data and enables are sampled before the edge. Independent
  // NBA processes can commit in either order (IEEE 1800-2017 4.6, 4.7, 4.9.4).
  // Match EBMC: distinct writes both commit, an enabled collision picks one
  // complete word, and every address without an enabled write retains its data.
  nondet_symbol_exprt second_wins{
    id2string(symbol.name) + "::write_order", bool_typet{}};
  auto allowed = and_exprt{
    enable,
    or_exprt{
      not_exprt{first->second.enable},
      notequal_exprt{first->second.address, store.where()},
      second_wins}};
  first_ram_ports.erase(first);
  return if_exprt{
    allowed, with_exprt{previous, store.where(), store.new_value()}, previous};
}

/*******************************************************************\

Function: verilog_synthesist::synth_always_base

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_always_base(
  const verilog_always_baset &module_item)
{
  if(module_item.id() == ID_verilog_always)
    construct = constructt::ALWAYS;
  else if(module_item.id() == ID_verilog_always_comb)
    construct = constructt::ALWAYS_COMB;
  else if(module_item.id() == ID_verilog_always_ff)
    construct = constructt::ALWAYS_FF;
  else if(module_item.id() == ID_verilog_always_latch)
  {
    throw errort().with_location(module_item.source_location())
      << "no synthesis support for always_latch";
  }
  else
    DATA_INVARIANT(
      false, "unknown always construct: " + module_item.id_string());

  event_guard=event_guardt::NONE;
  ram_word_writes.clear();
  ram_clock.make_nil();
  if(construct == constructt::ALWAYS && module_item.statement().id() == ID_event_guard)
  {
    const auto &guard = to_verilog_event_guard(module_item.statement()).guard();
    const exprt &event = guard.operands().size() == 1 &&
                         guard.id() != ID_posedge && guard.id() != ID_negedge
                           ? guard.operands().front()
                           : guard;
    if(event.id() == ID_posedge || event.id() == ID_negedge)
      ram_clock = event;
  }


  value_mapt always_value_map;
  DATA_INVARIANT(value_map == nullptr, "always/initial must not nest");
  value_map=&always_value_map;

  synth_statement(module_item.statement());

  for(const auto & it : value_map->final.changed)
  {
    assignmentt &assignment=assignments[it];
    assignment.next.value = commit_ram_port(
      symbol_table_lookup(it),
      std::move(value_map->final.symbol_map[it]),
      assignment.next.value,
      module_item.source_location());
    assignment.next.move_assignments();
  }

  ram_word_writes.clear();
  ram_clock.make_nil();
  value_map=NULL;
}

/*******************************************************************\

Function: verilog_synthesist::synth_initial

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_initial(
  const verilog_initialt &module_item)
{
  if(module_item.operands().size()!=1)
  {
    throw errort().with_location(module_item.source_location())
      << "initial module item expected to have one operand";
  }

  if(ignore_initial)
    return;

  construct=constructt::INITIAL;
  event_guard=event_guardt::NONE;

  value_mapt initial_value_map;
  DATA_INVARIANT(value_map == nullptr, "always/initial must not nest");
  value_map=&initial_value_map;

  synth_statement(module_item.statement());

  for(const auto & it : value_map->final.changed)
  {
    assignmentt &assignment=assignments[it];
    assignment.init.value=value_map->final.symbol_map[it];
    assignment.init.move_assignments();
  }

  value_map=NULL;
}

/*******************************************************************\

Function: verilog_synthesist::synth_asertion_item

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_assertion_item(
  const verilog_assertion_itemt &assertion_item)
{
  // 1800-2017
  // 16.4.3 Deferred assertions outside procedural code
  //
  // module m (input a, b);
  //  a1: assert #0 (a == b);
  // endmodule
  //  ---->
  // module m (input a, b);
  //   always_comb begin
  //     a1: assert #0 (a == b);
  //   end
  // endmodule

  construct = constructt::ALWAYS_COMB;
  event_guard = event_guardt::NONE;

  value_mapt always_value_map;
  DATA_INVARIANT(value_map == nullptr, "always/initial must not nest");
  value_map = &always_value_map;
  synth_statement(assertion_item.statement());
  value_map = NULL;
}

/*******************************************************************\

Function: verilog_synthesist::make_supply_value

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_synthesist::make_supply_value(
  const irep_idt &decl_class,
  const typet &type)
{
  if(type.id() == ID_array)
  {
    auto &array_type = to_array_type(type);
    auto element = make_supply_value(decl_class, array_type.element_type());
    return array_of_exprt(element, array_type);
  }
  else if(type.id() == ID_unsignedbv)
  {
    if(decl_class == ID_supply0)
      return from_integer(0, type);
    else
      return from_integer(
        power(2, to_unsignedbv_type(type).get_width()) - 1, type);
  }
  else if(type.id() == ID_signedbv)
  {
    if(decl_class == ID_supply0)
      return from_integer(0, type);
    else
      return from_integer(-1, type);
  }
  else if(type.id() == ID_bool)
  {
    if(decl_class == ID_supply0)
      return false_exprt();
    else
      return true_exprt();
  }
  else
  {
    throw errort() << decl_class << " for unexpected type " << to_string(type);
  }
}

/*******************************************************************\

Function: verilog_synthesist::synth_decl

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_decl(const verilog_declt &statement) {
  // Look for supply0 and supply1 port class.
  if(statement.get_class() == ID_supply0 || statement.get_class() == ID_supply1)
  {
    for(auto &declarator : statement.declarators())
    {
      DATA_INVARIANT(declarator.id() == ID_declarator, "must have declarator");

      auto symbol_expr = declarator.symbol_expr();
      const symbolt &symbol = ns.lookup(symbol_expr);

      if(!symbol.is_lvalue)
      {
        // much like a continuous assignment
        const auto value =
          make_supply_value(statement.get_class(), symbol_expr.type());
        verilog_continuous_assignt assign(equal_exprt(symbol_expr, value));
        assign.add_source_location() = declarator.source_location();
        synth_continuous_assign(assign);
      }
    }
  }

  for(auto &declarator : statement.declarators())
  {
    DATA_INVARIANT(declarator.id() == ID_declarator, "must have declarator");

    auto lhs = declarator.symbol_expr();

    local_symbols.insert(lhs.identifier());

    // This is reg x = ... or wire x = ...
    if(declarator.has_value())
    {
      // These are only allowed for module-level declarations,
      // not block-level.
      construct=constructt::INITIAL;
      event_guard=event_guardt::NONE;

      auto rhs = declarator.value();
      const symbolt &symbol = ns.lookup(lhs);

      if(symbol.is_lvalue)
      {
        // much like: initial LHS=RHS;
        verilog_initialt initial;
        initial.statement()=verilog_blocking_assignt(lhs, rhs);
        initial.statement().add_source_location() =
          declarator.source_location();
        initial.add_source_location() = declarator.source_location();
        synth_initial(initial);
      }
      else
      {
        // much like a continuous assignment
        verilog_continuous_assignt assign(equal_exprt(lhs, rhs));
        assign.add_source_location() = declarator.source_location();
        synth_continuous_assign(assign);
      }
    }
    else if(initial_zero)
    {
      const symbolt &symbol = ns.lookup(lhs);

      if(symbol.is_lvalue)
      {
        // much like: initial LHS=0;
        auto rhs_opt = verilog_default_initializer(lhs.type());
        if(!rhs_opt.has_value())
        {
          throw errort().with_location(declarator.source_location())
            << "cannot default-initialize `" << to_string(lhs) << "'";
        }
        verilog_initialt initial{verilog_blocking_assignt{lhs, *rhs_opt}};
        initial.statement().add_source_location() =
          declarator.source_location();
        initial.add_source_location() = declarator.source_location();
        synth_initial(initial);
      }
    }
  }
}

/*******************************************************************\

Function: verilog_synthesist::synth_function_or_task_decl

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_function_or_task_decl(
  const verilog_function_or_task_declt &statement)
{
}

/*******************************************************************\

Function: verilog_synthesist::synth_block

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_block(const verilog_blockt &statement)
{
  for(auto &block_statement : statement.statements())
    synth_statement(block_statement);
}

/*******************************************************************\

Function: verilog_synthesist::synth_break

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_break(const verilog_breakt &statement)
{
  PRECONDITION(loop_frame.has_value());

  loop_frame.value().break_statement_states.push_back(*value_map);

  // set guard to false
  value_map->guard.push_back(false_exprt{});
}

/*******************************************************************\

Function: verilog_synthesist::synth_continue

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_continue(const verilog_continuet &statement)
{
  PRECONDITION(loop_frame.has_value());

  loop_frame.value().continue_statement_states.push_back(*value_map);

  // set guard to false
  value_map->guard.push_back(false_exprt{});
}

/*******************************************************************\

Function: verilog_synthesist::synth_continuous_assign

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_continuous_assign(
  const verilog_continuous_assignt &module_item)
{
  construct=constructt::OTHER;

  forall_operands(it, module_item)
  {
    if(it->id()!=ID_equal || it->operands().size()!=2)
    {
      throw errort().with_location(it->source_location())
        << "unexpected continuous assignment";
    }

    // we basically re-write this into an always block:
    // assign x=y;  -->   always @(*) force x=y;
    verilog_forcet assignment;

    assignment.lhs() = to_equal_expr(*it).lhs();
    assignment.rhs() = to_equal_expr(*it).rhs();
    assignment.add_source_location() = module_item.source_location();

    verilog_event_guardt event_guard;
    event_guard.add_source_location()=module_item.source_location();
    event_guard.body() = assignment;

    verilog_always_baset always(
      ID_verilog_always, event_guard, module_item.source_location());
    synth_always_base(always);
  }
}

/*******************************************************************\

Function: verilog_synthesist::synth_force

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_force(const verilog_forcet &statement)
{
  synth_force_rec(statement.lhs(), statement.rhs());
}

/*******************************************************************\

Function: verilog_synthesist::synth_force

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_force_rec(
  const exprt &lhs,
  const exprt &rhs)
{
  if(lhs.id()==ID_concatenation)
  {
    // split it up
    mp_integer offset = 0;

    // do it from right to left

    for(exprt::operandst::const_reverse_iterator
        it=lhs.operands().rbegin();
        it!=lhs.operands().rend();
        it++)
    {
      auto offset_constant = from_integer(offset, natural_typet{});

      if(it->type().id()==ID_bool)
      {
        extractbit_exprt bit_extract(rhs, offset_constant);
        ++offset;
        synth_force_rec(*it, bit_extract);
      }
      else if(it->type().id()==ID_signedbv ||
              it->type().id()==ID_unsignedbv)
      {
        auto width = get_width(it->type());
        extractbits_exprt bit_extract(rhs, offset_constant, it->type());
        synth_force_rec(*it, bit_extract);
        offset+=width;
      }
      else
      {
        throw errort().with_location(it->source_location())
          << "continuous assignment to type `" << to_string(it->type())
          << "' not supported";
      }
    }

    return;
  }

  // get symbol
  const symbolt &symbol=assignment_symbol(lhs);

  auto lhs_synth = synth_expr(lhs, symbol_statet::CURRENT);
  auto rhs_synth = synth_expr(rhs, symbol_statet::CURRENT);
  record_driver(symbol, lhs_synth, true);
  if(
    symbol.is_lvalue && symbol.type.id() == ID_array &&
    to_verilog_array_type(symbol.type).is_unpacked())
    local_symbols.insert(symbol.name);

  // Keep unpacked variables assignable until their drivers are all known.
  // Other assignments keep the original wire-demotion path.
  if(
    symbol.type.id() != ID_array ||
    !to_verilog_array_type(symbol.type).is_unpacked() ||
    !symbol.is_lvalue)
  {
    assignmentt &assignment = assignments[symbol.name];
    assignment.type = event_guardt::COMBINATIONAL;

    if(symbol.is_lvalue)
    {
      warning().source_location = symbol.location;
      warning() << "Making " << symbol.display_name() << " a wire" << eom;
      symbol_table_lookup(symbol.name).is_lvalue = false;
      demoted_to_wire.insert(symbol.name);
    }
  }

  equal_exprt equality{std::move(lhs_synth), std::move(rhs_synth)};
  invars.push_back(std::move(equality));
}

void verilog_synthesist::record_driver(
  const symbolt &symbol,
  const exprt &lhs,
  bool continuous)
{
  driver_elementt element;
  if(
    symbol.type.id() == ID_array &&
    to_verilog_array_type(symbol.type).is_unpacked())
  {
    const exprt *part = &lhs;
    while(!part->operands().empty())
    {
      const auto &base = part->operands().front();
      if(base.id() == ID_symbol)
      {
        if(part->id() == ID_index)
          element = numeric_cast<mp_integer>(
            simplify_expr(to_index_expr(*part).index(), ns));
        break;
      }
      part = &base;
    }
  }

  auto &own = continuous ? continuously_assigned : procedurally_assigned;
  const auto &other = continuous ? procedurally_assigned : continuously_assigned;
  const auto existing = other.find(symbol.name);
  if(
    existing != other.end() &&
    (!element || existing->second.count({}) || existing->second.count(element)))
  {
    throw errort().with_location(lhs.source_location())
      << "variable " << symbol.display_name()
      << " is written by both a continuous assignment and a procedural "
         "block on overlapping elements";
  }
  own[symbol.name].insert(std::move(element));
}

/*******************************************************************\

Function: verilog_synthesist::synth_assign

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_assign(const verilog_assignt &statement)
{
  if(construct == constructt::OTHER)
  {
    throw errort().with_location(statement.source_location())
      << "unexpected assignment statement";
  }

  exprt lhs = statement.lhs();
  lhs = synth_lhs_expr(lhs);

  exprt rhs = statement.rhs();
  rhs = synth_expr(rhs, symbol_statet::CURRENT);

  irep_idt compound_id = irep_idt{};

  if(statement.id() == ID_verilog_blocking_assign_plus)
    compound_id = ID_plus;
  else if(statement.id() == ID_verilog_blocking_assign_minus)
    compound_id = ID_minus;
  else if(statement.id() == ID_verilog_blocking_assign_mult)
    compound_id = ID_mult;
  else if(statement.id() == ID_verilog_blocking_assign_div)
    compound_id = ID_div;
  else if(statement.id() == ID_verilog_blocking_assign_mod)
    compound_id = ID_mod;
  else if(statement.id() == ID_verilog_blocking_assign_bitand)
    compound_id = ID_bitand;
  else if(statement.id() == ID_verilog_blocking_assign_bitor)
    compound_id = ID_bitor;
  else if(statement.id() == ID_verilog_blocking_assign_bitxor)
    compound_id = ID_bitxor;
  else if(statement.id() == ID_verilog_blocking_assign_lshr)
    compound_id = ID_lshr;
  else if(statement.id() == ID_verilog_blocking_assign_lshl)
    compound_id = ID_shl;
  else if(statement.id() == ID_verilog_blocking_assign_ashr)
    compound_id = ID_ashr;
  else if(statement.id() == ID_verilog_blocking_assign_ashl)
    compound_id = ID_shl;

  if(compound_id != irep_idt{})
  {
    auto lhs_synth = synth_expr(lhs, symbol_statet::CURRENT);
    rhs = binary_exprt{std::move(lhs_synth), compound_id, rhs, rhs.type()};
  }

  // Can the rhs be simplified to a constant, for propagation?
  auto rhs_simplified =
      pure_sva_depth ? simplify_sva_expression(rhs) : simplify_expr(rhs, ns);

  if(pure_sva_depth || rhs_simplified.is_constant())
    rhs = rhs_simplified;

  bool blocking = statement.id() != ID_verilog_non_blocking_assign;

  assignment_rec(lhs, rhs, blocking);
}

/*******************************************************************\

Function: verilog_synthesist::synth_assert_assume_cover

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_assert_assume_cover(
  const verilog_assert_assume_cover_statementt &statement)
{
  const irep_idt &identifier = statement.identifier();
  symbolt &symbol=symbol_table_lookup(identifier);

  // This covers both immediate assert/cover and procedural concurrent assert/cover.
  // Cadence SMV assertions are treated as immediate assertions,
  // but this is to be checked.
  // Arguments to procedural concurrent assertions are complex
  // (1800-2017 16.14.6.1)
  {
    exprt cond_for_comment = statement.condition();

    // Are we in an initial or always block?
    if(construct != constructt::INITIAL)
    {
      // one of the 'always' variants -- assertions and assumptions have an implicit 'always'
      if(
        statement.id() != ID_verilog_cover_property &&
        statement.id() != ID_verilog_cover_sequence &&
        statement.id() != ID_verilog_immediate_cover)
      {
        if(cond_for_comment.id() != ID_sva_always)
          cond_for_comment = sva_always_exprt(cond_for_comment);
      }
    }

    // mark 'assume' and 'cover' properties as such
    if(
      statement.id() == ID_verilog_assume_property ||
      statement.id() == ID_verilog_restrict_property ||
      statement.id() == ID_verilog_immediate_assume ||
      statement.id() == ID_verilog_smv_assume)
    {
      cond_for_comment = sva_assume_exprt(cond_for_comment);
    }
    else if(
      statement.id() == ID_verilog_immediate_cover ||
      statement.id() == ID_verilog_cover_property ||
      statement.id() == ID_verilog_cover_sequence)
    {
      // 'cover' properties are existential
      cond_for_comment = sva_cover_exprt(cond_for_comment);
    }

    symbol.location.set_comment(veval::frontend::describeExpression(cond_for_comment, ns));
  }

  exprt cond;

  // Are we in an initial or always block?
  if(construct == constructt::INITIAL)
  {
    if(
      statement.id() == ID_verilog_immediate_assert ||
      statement.id() == ID_verilog_immediate_assume ||
      statement.id() == ID_verilog_immediate_cover)
    {
      cond = synth_expr(statement.condition(), symbol_statet::CURRENT);
    }
    else
    {
      // procedural concurrent -- evaluated just before the clock tick
      cond = synth_expr(statement.condition(), symbol_statet::SYMBOL);
    }

    // add the guard
    cond = guarded_expr(cond);
  }
  else // one of the 'always' variants
  {
    cond = synth_expr(statement.condition(), symbol_statet::CURRENT);

    // add the guard
    cond = guarded_expr(cond);

    // assertions and assumptions have an implicit 'always'
    if(
      statement.id() != ID_verilog_cover_property &&
      statement.id() != ID_verilog_cover_sequence &&
      statement.id() != ID_verilog_immediate_cover)
    {
      if(cond.id() != ID_sva_always)
        cond = sva_always_exprt(cond);
    }
  }

  // mark 'assume' and 'cover' properties as such
  if(
    statement.id() == ID_verilog_assume_property ||
    statement.id() == ID_verilog_restrict_property ||
    statement.id() == ID_verilog_immediate_assume ||
    statement.id() == ID_verilog_smv_assume)
  {
    cond = sva_assume_exprt(cond);
  }
  else if(
    statement.id() == ID_verilog_immediate_cover ||
    statement.id() == ID_verilog_cover_property)
  {
    // 'cover' properties are existential
    cond = sva_cover_exprt{cond};
  }
  else if(statement.id() == ID_verilog_cover_sequence)
  {
    // 'cover' properties are existential
    cond = sva_cover_exprt{sva_sequence_property_exprt{cond}};
  }

  // 1800-2017 16.12.2 Sequence property
  if(
    statement.id() == ID_verilog_cover_property ||
    statement.id() == ID_verilog_cover_sequence)
  {
    set_default_sequence_semantics(cond, sva_sequence_semanticst::STRONG);
  }
  else
  {
    set_default_sequence_semantics(cond, sva_sequence_semanticst::WEAK);
  }

  symbol.value = std::move(cond);
}

/*******************************************************************\

Function: verilog_synthesist::synth_assert_assume_cover

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_assert_assume_cover(
  const verilog_assert_assume_cover_module_itemt &module_item)
{
  // These are static concurrent assert/cover module items.
  const irep_idt &identifier = module_item.identifier();
  symbolt &symbol=symbol_table_lookup(identifier);

  {
    exprt cond_for_comment = module_item.condition();

    if(
      module_item.id() == ID_verilog_assert_property ||
      module_item.id() == ID_verilog_assume_property ||
      module_item.id() == ID_verilog_restrict_property)
    {
      // Concurrent assertions and assumptions come with an implicit 'always'
      // (1800-2017 Sec 16.12.11).
      if(cond_for_comment.id() != ID_sva_always)
        cond_for_comment = sva_always_exprt{cond_for_comment};
    }
    else if(
      module_item.id() == ID_verilog_cover_property ||
      module_item.id() == ID_verilog_cover_sequence)
    {
      // 'cover' requirements are existential.
      cond_for_comment = sva_cover_exprt{cond_for_comment};
    }

    symbol.location.set_comment(veval::frontend::describeExpression(cond_for_comment, ns));
  }

  construct=constructt::OTHER;

  auto cond = synth_expr(module_item.condition(), symbol_statet::SYMBOL);

  // defaults apply
  apply_defaults(cond);

  if(module_item.id() == ID_verilog_assert_property)
  {
    // Concurrent assertions come with an implicit 'always'
    // (1800-2017 Sec 16.12.11).
    if(cond.id() != ID_sva_always)
      cond = sva_always_exprt{cond};
  }
  else if(
    module_item.id() == ID_verilog_assume_property ||
    module_item.id() == ID_verilog_restrict_property)
  {
    // Concurrent assumptions come with an implicit 'always'
    // (1800-2017 Sec 16.12.11).
    if(cond.id() != ID_sva_always)
      cond = sva_always_exprt{cond};

    // mark assumptions
    cond = sva_assume_exprt{cond};
  }
  else if(module_item.id() == ID_verilog_cover_property)
  {
    // 'cover' requirements are existential.
    cond = sva_cover_exprt{cond};
  }
  else if(module_item.id() == ID_verilog_cover_sequence)
  {
    // 'cover' requirements are existential.
    cond = sva_cover_exprt{sva_sequence_property_exprt{cond}};
  }
  else
    PRECONDITION(false);

  // 1800-2017 16.12.2 Sequence property
  if(
    module_item.id() == ID_verilog_cover_property ||
    module_item.id() == ID_verilog_cover_sequence)
  {
    set_default_sequence_semantics(cond, sva_sequence_semanticst::STRONG);
  }
  else
  {
    set_default_sequence_semantics(cond, sva_sequence_semanticst::WEAK);
  }

  symbol.value = std::move(cond);
}

/*******************************************************************\

Function: verilog_synthesist::synth_assume

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_assume(
  const verilog_assume_statementt &statement)
{
  construct=constructt::OTHER;

  auto condition = synth_expr(statement.condition(), symbol_statet::CURRENT);

  // add the guard
  condition = guarded_expr(condition);

  // add it as an invariant
  invars.push_back(condition);
}

/*******************************************************************\

Function: verilog_synthesist::synth_assume

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_assume(
  const verilog_assert_assume_cover_module_itemt &module_item)
{
  auto condition = synth_expr(to_binary_expr(module_item).op0(), symbol_statet::SYMBOL);

  // add it as an invariant
  invars.push_back(condition);
}

/*******************************************************************\

Function: verilog_synthesist::case_comparison

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_synthesist::case_comparison(
  const exprt &case_operand,
  const exprt &pattern)
{
  // the pattern has the max type, not the case operand
  const typet &pattern_type=pattern.type();

  // we need to take case of ?, x, z in the pattern
  if(is_aval_bval(pattern_type))
  {
    // We are using masking based on the pattern.
    // The aval is the comparison value, and the
    // negation of bval is the mask.
    auto pattern_aval = ::aval(pattern);
    auto pattern_bval = ::bval(pattern);
    auto mask_expr = bitnot_exprt{pattern_bval};

    auto case_operand_casted = typecast_exprt{
      typecast_exprt::conditional_cast(
        case_operand, aval_bval_underlying(pattern_type)),
      mask_expr.type()};

    return equal_exprt{
      bitand_exprt{case_operand_casted, mask_expr},
      bitand_exprt{pattern_aval, mask_expr}};
  }

  // 2-valued comparison
  exprt case_operand_casted =
    typecast_exprt::conditional_cast(case_operand, pattern_type);

  return equal_exprt(case_operand_casted, pattern);
}

/*******************************************************************\

Function: verilog_synthesist::synth_case_values

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_synthesist::synth_case_values(
  const exprt &values,
  const exprt &case_operand)
{
  if(values.id()==ID_default)
    return true_exprt();

  exprt::operandst op;

  op.reserve(values.operands().size());

  forall_operands(it, values)
  {
    auto pattern = synth_expr(*it, symbol_statet::CURRENT);
    op.push_back(case_comparison(case_operand, pattern));
  }

  return disjunction(op);
}

/*******************************************************************\

Function: verilog_synthesist::synth_case

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_case(
  const verilog_case_statement_baset &statement)
{
  if(statement.operands().size()<1)
  {
    throw errort().with_location(statement.source_location())
      << "case statement expected to have at least one operand";
  }

  // do the argument of the case
  auto case_operand =
    synth_expr(statement.case_operand(), symbol_statet::CURRENT);

  // we convert the rest to if-then-else
  exprt start;
  exprt *last_if=&start;
  std::optional<verilog_statementt> default_case;

  for(unsigned i=1; i<statement.operands().size(); i++)
  {
    const exprt &e=statement.operands()[i];

    if(e.id()!=ID_case_item)
    {
      throw errort() << "expected case_item";
    }

    auto &case_item = to_verilog_case_item(e);

    // default?
    if(case_item.is_default())
      default_case = case_item.case_statement();
    else
    {
      exprt if_statement(ID_if);
      if_statement.reserve_operands(3);
      if_statement.add_to_operands(
        synth_case_values(case_item.case_value(), case_operand));
      if_statement.add_to_operands(case_item.case_statement());

      last_if->add_to_operands(std::move(if_statement));
      last_if = &last_if->operands().back();
    }
  }

  if(default_case.has_value())
  {
    // Attach the 'default' to the final 'if' as 'else'
    last_if->add_to_operands(std::move(default_case.value()));
  }

  // synthesize the new if-then-else

  if(!start.operands().empty())
    synth_statement(
      static_cast<verilog_statementt &>(to_multi_ary_expr(start).op0()));
}

/*******************************************************************\

Function: verilog_synthesist::synth_if

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_if(
  const verilog_ift &statement)
{
  auto if_cond = synth_expr(statement.cond(), symbol_statet::CURRENT);
  if(pure_sva_depth)
    if_cond = simplify_sva_expression(if_cond);

  if(if_cond.is_true())
  {
    synth_statement(statement.then_case());
    return;
  }

  if(pure_sva_depth && if_cond.is_false())
  {
    if(statement.has_else_case())
      synth_statement(statement.else_case());
    return;
  }

  // save current value_map pointer
  value_mapt *old_map=value_map;

  // produce new value maps
  value_mapt true_map(*value_map), false_map(*value_map);

  true_map.clear_changed();
  true_map.guard.push_back(if_cond);

  false_map.clear_changed();
  false_map.guard.push_back(not_exprt{if_cond});

  // 'then' case
  {
    value_map=&true_map;
    synth_statement(statement.then_case());
  }

  // 'else' case
  if(statement.has_else_case())
  {
    value_map=&false_map;
    synth_statement(statement.else_case());
  }

  // restore and merge
  value_map=old_map;

  // merge current map
  merge(
    if_cond, true_map.current, false_map.current, false, value_map->current);

  // merge final map
  merge(if_cond, true_map.final, false_map.final, true, value_map->final);
}

/*******************************************************************\

Function: verilog_synthesist::merge

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::merge(
  const exprt &guard,
  const value_mapt::mapt &true_map,
  const value_mapt::mapt &false_map,
  bool use_previous_assignments,
  value_mapt::mapt &dest)
{
  // get true_map.changed + false_map.changed

  std::set<irep_idt> changed;

  changed.insert(true_map.changed.begin(), true_map.changed.end());
  changed.insert(false_map.changed.begin(), false_map.changed.end());

  for(const auto & it : changed)
  {
    const symbolt &symbol=ns.lookup(it);

    exprt true_value=current_value(true_map, symbol, use_previous_assignments);
    exprt false_value=current_value(false_map, symbol, use_previous_assignments);

    // this is a phi-node equivalent
    exprt value = if_exprt{guard, true_value, false_value, symbol.type};
    if(pure_sva_depth)
    {
      // Without synthesis wires, repeatedly merging unchanged values expands
      // a bounded reference loop exponentially. Simplify each merge while the
      // expression is still small, before a later read substitutes it again.
      value = simplify_sva_expression(value);
      if(can_cast_type<bitvector_typet>(value.type()))
        value.set("#veval_sva_assignment_boundary", true);
    }

    dest.symbol_map[symbol.name].swap(value);
    dest.changed.insert(symbol.name);
  }
}

/*******************************************************************\

Function: verilog_synthesist::synth_event_guard

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_event_guard(
  const verilog_event_guardt &statement)
{
  if(statement.operands().size()!=2)
  {
    throw errort().with_location(statement.source_location())
      << "event_guard expected to have two operands";
  }

  if(event_guard!=event_guardt::NONE)
  {
    throw errort().with_location(statement.source_location())
      << "event guard already specified";
  }

  const exprt &event_guard_expr=statement.guard();

  bool edge=false;

  // these guards are ORed
  exprt::operandst guards;

  forall_operands(it, event_guard_expr)
    if(it->id()==ID_posedge || it->id()==ID_negedge)
    {
      edge=true;

      if(it->operands().size()!=1)
      {
        throw errort().with_location(it->source_location())
          << "pos/negedge expected to have one operand";
      }

      irep_idt identifier="conf::clock_enable_mode";

      // check symbol_table for clock guard

      if(symbol_table.symbols.find(identifier)!=symbol_table.symbols.end())
      {
        // found! we make it a guard

        auto &op = to_unary_expr(*it).op();

        if(op.type().id() == ID_bool)
          guards.push_back(op);
        else
        {
          // get LSB
          guards.push_back(extractbit_exprt{op, integer_typet{}.zero_expr()});
        }

        throw errort() << "Notice: using clock guard " << identifier;
      }
    }

  event_guard=edge?event_guardt::CLOCK:event_guardt::COMBINATIONAL;

  if(guards.empty())
    synth_statement(statement.body());
  else
  {
    // new guards!
    exprt guard_expr=disjunction(guards);

    value_mapt *old_map=value_map;
    value_mapt true_map(*value_map), false_map(*value_map);
    true_map.clear_changed();
    false_map.clear_changed();

    value_map=&true_map;
    synth_statement(statement.body());

    value_map=old_map;
    merge(guard_expr, true_map.current, false_map.current, false, value_map->current);
    merge(guard_expr, true_map.final, false_map.final, true, value_map->final);
  }

  event_guard=event_guardt::NONE;
}

/*******************************************************************\

Function: verilog_synthesist::synth_delay

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_delay(
  const verilog_delayt &statement)
{
  if(statement.operands().size()!=2)
  {
    throw errort().with_location(statement.source_location())
      << "delay expected to have two operands";
  }

  synth_statement(statement.body());
}

/*******************************************************************\

Function: verilog_synthesist::synth_for

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_for(const verilog_fort &statement)
{
  if(statement.operands().size()!=4)
  {
    throw errort().with_location(statement.source_location())
      << "for expected to have four operands";
  }

  auto old_loop_frame = std::move(loop_frame);
  loop_frame = loop_framet{};

  for(auto &init : statement.initialization())
  {
    // either an assignment or a declaration with assignment
    if(
      init.id() == ID_verilog_blocking_assign ||
      init.id() == ID_verilog_non_blocking_assign)
    {
      synth_statement(init);
    }
    else if(init.id() == ID_decl)
    {
      // turn into a blocking assignment
      auto &decl = to_verilog_decl(init);
      for(auto &declarator : decl.declarators())
      {
        DATA_INVARIANT(
          declarator.value().is_not_nil(),
          "for-init declarator must have value");
        auto assignment = verilog_blocking_assignt{
          declarator.symbol_expr(), declarator.value()};
        synth_assign(assignment);
      }
    }
    else
    {
      DATA_INVARIANT_WITH_DIAGNOSTICS(
        false, "unexpected initialization in for loop", init.pretty());
    }
  }

  while(true)
  {
    loop_frame.value().continue_statement_states.clear();

    DATA_INVARIANT(
      statement.condition().type().id() == ID_bool,
      "for condition must be Boolean");

    auto guard_value_opt = synthesis_constant(statement.condition());

    if(!guard_value_opt.has_value())
    {
      throw errort().with_location(statement.condition().source_location())
        << "synthesis failed to evaluate loop guard: `"
        << to_string(statement.condition()) << '\'';
    }

    if(guard_value_opt.value() == 0)
      break;

    // execute the body
    synth_statement(statement.body());

    // merge in edges from 'continue' statements, if any
    for(auto &state : loop_frame.value().continue_statement_states)
    {
      auto guard_expr = conjunction(state.guard);
      merge(
        guard_expr,
        state.current,
        value_map->current,
        false,
        value_map->current);
      merge(guard_expr, state.final, value_map->final, true, value_map->final);
    }

    // execute the step statement
    synth_statement(statement.inc_statement());
  }

  // Merge in edges from 'break' statements, if any. These come
  // in program order, hence process in reverse order.
  auto &break_states = loop_frame.value().break_statement_states;

  for(auto state_it = break_states.rbegin(); state_it != break_states.rend();
      ++state_it)
  {
    auto &state = *state_it;
    auto guard_expr = conjunction(state.guard);
    merge(
      guard_expr, state.current, value_map->current, false, value_map->current);
    merge(guard_expr, state.final, value_map->final, true, value_map->final);
  }

  loop_frame = std::move(old_loop_frame);
}

/*******************************************************************\

Function: verilog_synthesist::synth_prepostincdec

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_prepostincdec(const verilog_statementt &statement)
{
  if(statement.operands().size()!=1)
  {
    throw errort().with_location(statement.source_location())
      << statement.id() << " expected to have one operand";
  }

  const auto &op = to_unary_expr(statement).op();

  // stupid implementation
  exprt one = from_integer(1, op.type());

  bool increment =
    statement.id() == ID_preincrement || statement.id() == ID_postincrement;

  exprt rhs;

  if(increment)
    rhs = plus_exprt(op, one);
  else
    rhs = minus_exprt(op, one);

  verilog_blocking_assignt assignment{op, rhs};
  assignment.add_source_location()=statement.source_location();

  synth_statement(assignment);
}

/*******************************************************************\

Function: verilog_synthesist::synth_while

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_while(
  const verilog_whilet &statement)
{
  if(statement.operands().size()!=2)
  {
    throw errort().with_location(statement.source_location())
      << "while expected to have two operands";
  }

  auto old_loop_frame = std::move(loop_frame);
  loop_frame = loop_framet{};

  while(true)
  {
    loop_frame.value().continue_statement_states.clear();

    exprt tmp_guard=statement.condition();
    tmp_guard = typecast_exprt{tmp_guard, bool_typet{}};
    tmp_guard = synth_expr(tmp_guard, symbol_statet::CURRENT);
    simplify(tmp_guard, ns);

    if(!tmp_guard.is_constant())
    {
      throw errort().with_location(statement.body().source_location())
        << "synthesis failed to evaluate loop guard: `" << to_string(tmp_guard)
        << '\'';
    }

    if(tmp_guard.is_false()) break;

    // execute the body
    synth_statement(statement.body());

    // merge in edges from 'continue' statements, if any
    for(auto &state : loop_frame.value().continue_statement_states)
    {
      auto guard_expr = conjunction(state.guard);
      merge(
        guard_expr,
        state.current,
        value_map->current,
        false,
        value_map->current);
      merge(guard_expr, state.final, value_map->final, true, value_map->final);
    }
  }

  // Merge in edges from 'break' statements, if any. These come
  // in program order, hence process in reverse order.
  auto &break_states = loop_frame.value().break_statement_states;

  for(auto state_it = break_states.rbegin(); state_it != break_states.rend();
      ++state_it)
  {
    auto &state = *state_it;
    auto guard_expr = conjunction(state.guard);
    merge(
      guard_expr, state.current, value_map->current, false, value_map->current);
    merge(guard_expr, state.final, value_map->final, true, value_map->final);
  }

  loop_frame = std::move(old_loop_frame);
}

/*******************************************************************\

Function: verilog_synthesist::synth_repeat

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_repeat(
  const verilog_repeatt &statement)
{
  if(statement.operands().size()!=2)
  {
    throw errort().with_location(statement.source_location())
      << "repeat expected to have two operands";
  }

  throw errort().with_location(statement.source_location())
    << "cannot synthesize `repeat'";
}

/*******************************************************************\

Function: verilog_synthesist::synth_return

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_return(const verilog_returnt &statement)
{
  // There has to be a tf frame
  PRECONDITION(tf_frame.has_value());

  auto &frame = tf_frame.value();

  // return value?
  if(statement.has_value())
  {
    // assign to the symbol with the function's name
    DATA_INVARIANT(
      frame.return_value.has_value(),
      "return with value requires return value symbol");

    // we expect the type checker to make the types consistent
    DATA_INVARIANT(
      statement.value().type() == frame.return_value.value().type(),
      "return value and symbol must have consistent types");

    verilog_assignt assignment{
      ID_verilog_blocking_assign,
      frame.return_value.value(),
      statement.value()};

    synth_assign(assignment);
  }

  frame.return_statement_states.push_back(*value_map);

  // set guard to false
  value_map->guard.push_back(false_exprt{});
}

/*******************************************************************\

Function: verilog_synthesist::synth_forever

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_forever(
  const verilog_forevert &statement)
{
  if(statement.operands().size()!=1)
  {
    throw errort().with_location(statement.source_location())
      << "forever expected to have one operand";
  }

  throw errort().with_location(statement.source_location())
    << "cannot synthesize `forever'";
}

/*******************************************************************\

Function: verilog_synthesist::synth_function_call_or_task_enable

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_function_call_or_task_enable(
  const verilog_function_callt &statement)
{
  if(statement.is_system_function_call())
  {
    // ignore system functions
  }
  else
  {
    // this is essentially inlined
    const symbol_exprt &function = to_symbol_expr(statement.function());
    const symbolt &symbol = ns.lookup(function);

    if(symbol.type.id()!=ID_code)
    {
      throw errort().with_location(statement.source_location())
        << "expected function or task as first operand";
    }

    const code_typet &code_type=to_code_type(symbol.type);

    // preserve the previous call frame, if any
    auto old_tf_frame = tf_frame;

    // remember the guard
    auto entry_guard = value_map->guard;

    // create a fresh call frame
    tf_frame = tf_framet{};

    const code_typet::parameterst &parameters=
      code_type.parameters();

    const exprt::operandst &actuals = statement.arguments();

    if(parameters.size()!=actuals.size())
    {
      throw errort().with_location(statement.source_location())
        << "wrong number of arguments";
    }

    // do assignments to input parameters
    for(unsigned i=0; i<parameters.size(); i++)
    {
      const symbolt &a_symbol=ns.lookup(parameters[i].get_identifier());
      if(parameters[i].get_bool(ID_input))
      {
        verilog_blocking_assignt assignment{a_symbol.symbol_expr(), actuals[i]};
        assignment.add_source_location()=statement.source_location();
        synth_statement(assignment);
      }
    }

    for(auto &statement : symbol.value.operands())
      synth_statement(to_verilog_statement(statement));

    // merge in edges from 'return' statements, if any
    for(auto &state : tf_frame.value().return_statement_states)
    {
      auto guard_expr = conjunction(state.guard);
      merge(
        guard_expr,
        state.current,
        value_map->current,
        false,
        value_map->current);
      merge(guard_expr, state.final, value_map->final, true, value_map->final);
    }

    // restore the previous task/function frame
    tf_frame = old_tf_frame;
    value_map->guard = entry_guard;

    // do assignments to output parameters
    for(unsigned i=0; i<parameters.size(); i++)
    {
      const symbolt &a_symbol=ns.lookup(parameters[i].get_identifier());
      if(parameters[i].get_bool(ID_output))
      {
        verilog_blocking_assignt assignment{actuals[i], a_symbol.symbol_expr()};
        assignment.add_source_location()=statement.source_location();
        synth_statement(assignment);
      }
    }
  }
}

/*******************************************************************\

Function: verilog_synthesist::synth_statement

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_statement(
  const verilog_statementt &statement)
{
  if(pure_sva_depth && ++pure_sva_steps > 100000)
    throw errort().with_location(statement.source_location())
        << "SVA function expansion exceeds 100000 statements; loop is not "
           "finitely bounded here";
  if(statement.id()==ID_block)
    synth_block(to_verilog_block(statement));
  else if(statement.id() == ID_break)
    synth_break(to_verilog_break(statement));
  else if(
    statement.id() == ID_verilog_case || statement.id() == ID_verilog_casex ||
    statement.id() == ID_verilog_casez)
  {
    synth_case(to_verilog_case_statement_base(statement));
  }
  else if(
    statement.id() == ID_verilog_blocking_assign ||
    statement.id() == ID_verilog_blocking_assign_plus ||
    statement.id() == ID_verilog_blocking_assign_minus ||
    statement.id() == ID_verilog_blocking_assign_mult ||
    statement.id() == ID_verilog_blocking_assign_div ||
    statement.id() == ID_verilog_blocking_assign_mod ||
    statement.id() == ID_verilog_blocking_assign_bitand ||
    statement.id() == ID_verilog_blocking_assign_bitor ||
    statement.id() == ID_verilog_blocking_assign_bitxor ||
    statement.id() == ID_verilog_blocking_assign_lshr ||
    statement.id() == ID_verilog_blocking_assign_lshl ||
    statement.id() == ID_verilog_blocking_assign_ashr ||
    statement.id() == ID_verilog_blocking_assign_ashl)
  {
    synth_assign(to_verilog_assign(statement));
  }
  else if(statement.id() == ID_continue)
    synth_continue(to_verilog_continue(statement));
  else if(statement.id() == ID_procedural_continuous_assign)
  {
    throw errort().with_location(statement.source_location())
      << "synthesis of procedural continuous assignment not supported";
  }
  else if(
    statement.id() == ID_verilog_immediate_assert ||
    statement.id() == ID_verilog_assert_property ||
    statement.id() == ID_verilog_smv_assert ||
    statement.id() == ID_verilog_immediate_cover ||
    statement.id() == ID_verilog_cover_property ||
    statement.id() == ID_verilog_cover_sequence)
  {
    synth_assert_assume_cover(
      to_verilog_assert_assume_cover_statement(statement));
  }
  else if(
    statement.id() == ID_verilog_immediate_assume ||
    statement.id() == ID_verilog_assume_property ||
    statement.id() == ID_verilog_restrict_property ||
    statement.id() == ID_verilog_smv_assume)
  {
    synth_assert_assume_cover(
      to_verilog_assert_assume_cover_statement(statement));
  }
  else if(statement.id() == ID_verilog_expect_property)
  {
    throw errort().with_location(statement.source_location())
      << "synthesis of expect property not supported";
  }
  else if(statement.id() == ID_verilog_non_blocking_assign)
    synth_assign(to_verilog_assign(statement));
  else if(statement.id()==ID_force)
    synth_force(to_verilog_force(statement));
  else if(statement.id()==ID_if)
    synth_if(to_verilog_if(statement));
  else if(statement.id()==ID_event_guard)
    synth_event_guard(to_verilog_event_guard(statement));
  else if(statement.id()==ID_delay)
    synth_delay(to_verilog_delay(statement));
  else if(statement.id()==ID_for)
    synth_for(to_verilog_for(statement));
  else if(statement.id()==ID_while)
    synth_while(to_verilog_while(statement));
  else if(statement.id()==ID_repeat)
    synth_repeat(to_verilog_repeat(statement));
  else if(statement.id() == ID_return)
    synth_return(to_verilog_return(statement));
  else if(statement.id()==ID_forever)
    synth_forever(to_verilog_forever(statement));
  else if(statement.id()==ID_function_call)
    synth_function_call_or_task_enable(to_verilog_function_call(statement));
  else if(statement.id()==ID_preincrement ||
          statement.id()==ID_predecrement ||
          statement.id()==ID_postincrement ||
          statement.id()==ID_postdecrement)
    synth_prepostincdec(statement);
  else if(statement.id()==ID_decl)
  {
    auto decl_class = to_verilog_decl(statement).get_class();

    if(decl_class == ID_function || decl_class == ID_task)
    {
    }
    else
      synth_decl(to_verilog_decl(statement));
  }
  else if(statement.id()==ID_skip)
  {
    // do nothing
  }
  else if(statement.id() == ID_verilog_label_statement)
    synth_statement(to_verilog_label_statement(statement).statement());
  else if(statement.id() == ID_verilog_event_trigger)
  {
    // not synthesized
  }
  else
  {
    throw errort().with_location(statement.source_location())
      << "unexpected statement during synthesis: " << statement.id();
  }
}

/*******************************************************************\

Function: verilog_synthesist::synth_module_item

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_module_item(
  const verilog_module_itemt &module_item,
  transt &trans)
{
  if(module_item.id()==ID_specify)
  {
  }
  else if(module_item.id()==ID_decl)
  {
    auto decl_class = to_verilog_decl(module_item).get_class();

    if(decl_class == ID_function || decl_class == ID_task)
    {
      synth_function_or_task_decl(
        to_verilog_function_or_task_decl(module_item));
    }
    else
      synth_decl(to_verilog_decl(module_item));
  }
  else if(
    module_item.id() == ID_parameter_decl ||
    module_item.id() == ID_local_parameter_decl ||
    module_item.id() == ID_parameter_override)
  {
  }
  else if(
    module_item.id() == ID_verilog_always ||
    module_item.id() == ID_verilog_always_comb ||
    module_item.id() == ID_verilog_always_ff ||
    module_item.id() == ID_verilog_always_latch)
    synth_always_base(to_verilog_always_base(module_item));
  else if(module_item.id()==ID_initial)
    synth_initial(to_verilog_initial(module_item));
  else if(module_item.id()==ID_continuous_assign)
    synth_continuous_assign(to_verilog_continuous_assign(module_item));
  else if(module_item.id()==ID_inst)
    synth_module_instance(to_verilog_inst(module_item), trans);
  else if(module_item.id()==ID_inst_builtin)
    synth_module_instance_builtin(to_verilog_inst_builtin(module_item), trans);
  else if(module_item.id()==ID_generate_block)
  {
    auto &block_items = to_verilog_generate_block(module_item).module_items();

    // These may have separate default disable iff conditions.
    auto old_default_disable_iff = default_disable_iff;
    default_disable_iff = {};

    for(auto &block_item : block_items)
      find_defaults(block_item);

    // These are retained to record the scope.
    // Synthesis treats them like a block statement.
    for(auto &block_item : block_items)
    {
      synth_module_item(block_item, trans);
    }

    // restore previous default disable iff
    default_disable_iff = old_default_disable_iff;
  }
  else if(
    module_item.id() == ID_verilog_assert_property ||
    module_item.id() == ID_verilog_cover_property ||
    module_item.id() == ID_verilog_cover_sequence)
  {
    synth_assert_assume_cover(
      to_verilog_assert_assume_cover_module_item(module_item));
  }
  else if(
    module_item.id() == ID_verilog_assume_property ||
    module_item.id() == ID_verilog_restrict_property)
  {
    synth_assert_assume_cover(
      to_verilog_assert_assume_cover_module_item(module_item));
  }
  else if(module_item.id() == ID_verilog_assertion_item)
  {
    synth_assertion_item(to_verilog_assertion_item(module_item));
  }
  else if(module_item.id()==ID_task)
  {
    // ignore for now
  }
  else if(module_item.id() == ID_verilog_final)
  {
    // no synthesis semantics
  }
  else if(module_item.id() == ID_verilog_let)
  {
    // done already
  }
  else if(module_item.id() == ID_verilog_empty_item)
  {
  }
  else if(module_item.id() == ID_verilog_class)
  {
    // Class declarations are front-end metadata only.
  }
  else if(module_item.id() == ID_verilog_package_import)
  {
    // done already
  }
  else if(module_item.id() == ID_verilog_clocking)
  {
  }
  else if(module_item.id() == ID_verilog_covergroup)
  {
  }
  else if(module_item.id() == ID_verilog_default_clocking)
  {
  }
  else if(module_item.id() == ID_verilog_default_disable)
  {
    // handled by find_defaults
  }
  else if(module_item.id() == ID_verilog_property_declaration)
  {
  }
  else if(module_item.id() == ID_verilog_sequence_declaration)
  {
  }
  else if(module_item.id() == ID_function_call)
  {
  }
  else if(module_item.id() == ID_verilog_timeunit)
  {
  }
  else if(module_item.id() == ID_verilog_timeprecision)
  {
  }
  else if(module_item.id() == ID_verilog_specparam_decl)
  {
  }
  else if(module_item.id() == ID_verilog_modport_declaration)
  {
  }
  else if(module_item.id() == ID_verilog_interface)
  {
    // nested interface, 1800-2017 25.3
  }
  else
  {
    throw errort().with_location(module_item.source_location())
      << "unexpected module item during synthesis: " << module_item.id();
  }
}

/*******************************************************************\

Function: verilog_synthesist::find_defaults

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::find_defaults(const verilog_module_itemt &module_item)
{
  if(module_item.id() == ID_verilog_default_clocking)
  {
  }
  else if(module_item.id() == ID_verilog_default_disable)
  {
    if(default_disable_iff.has_value())
    {
      // it's an error to set the default more than once
      throw errort().with_location(module_item.source_location())
        << "default disable iff already set";
    }
    else
    {
      default_disable_iff = to_verilog_default_disable(module_item).cond();
    }
  }
}

/*******************************************************************\

Function: verilog_synthesist::apply_defaults

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::apply_defaults(exprt &expr)
{
  if(default_disable_iff.has_value() && expr.id() != ID_sva_disable_iff)
  {
    expr = sva_disable_iff_exprt{default_disable_iff.value(), std::move(expr)};
  }
}

/*******************************************************************\

Function: verilog_synthesist::symbol_expr

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_synthesist::symbol_expr(
  const symbolt &symbol,
  curr_or_nextt curr_or_next) const
{
  exprt result=exprt(curr_or_next==NEXT?ID_next_symbol:ID_symbol, symbol.type);
  result.set(ID_identifier, symbol.name);

  // The type may need to be lowered
  result.type() = verilog_lowering(result.type());

  return result;
}

void verilog_synthesist::synth_mixed_array(
  symbolt &symbol,
  assignmentt &assignment,
  transt &trans)
{
  const auto visible = symbol_expr(symbol, CURRENT);
  const auto &array = to_verilog_array_type(visible.type());
  const auto index_type = array.index_type();
  const auto &continuous = continuously_assigned.at(symbol.name);
  const auto &procedural = procedurally_assigned.at(symbol.name);

  if(assignment.type == event_guardt::CLOCK)
  {
    // The public array keeps its name and RHS references. Separate storage
    // holds the registered elements, so its transition cannot drive a wire.
    const auto prefix = id2string(symbol.name) + "::clocked";
    const auto suffix = std::to_string(symbol_table.next_unused_suffix(prefix));
    symbolt storage = symbol;
    storage.name = prefix + suffix;
    storage.base_name = id2string(symbol.base_name) + "::clocked" + suffix;
    storage.pretty_name = strip_verilog_root_prefix(storage.name);
    storage.value = nil_exprt{};
    storage.is_input = storage.is_output = false;
    storage.is_auxiliary = storage.is_state_var = true;
    CHECK_RETURN(!symbol_table.add(storage));
    if(symbol_names->initialized)
      symbol_names->names.insert(storage.name);

    auto stored = symbol_expr(storage, CURRENT);
    if(!assignment.init.value.is_nil())
      synth_assignments(storage, CURRENT, assignment.init.value, trans.init());
    if(assignment.next.value.is_nil())
      assignment.next.value = stored;
    synth_assignments(storage, NEXT, assignment.next.value, trans.trans());

    auto before = stored;
    before.id(ID_nondet_symbol);
    before.set("initial_value", true);
    for(const auto &element : continuous)
    {
      auto index = from_integer(*element, index_type);
      auto wire = index_exprt{visible, index, array.element_type()};
      before = with_exprt{std::move(before), std::move(index), std::move(wire)};
    }
    mixed_initial_reads.emplace(symbol.name, std::move(before));

    for(mp_integer i = 0; i < array.size_int(); ++i)
    {
      if(continuous.count(i))
        continue;
      auto index = from_integer(i, index_type);
      trans.invar().add_to_operands(equal_exprt{
        index_exprt{visible, index, array.element_type()},
        index_exprt{stored, index, array.element_type()}});
    }
  }
  else
  {
    for(const auto &element : procedural)
    {
      auto index = from_integer(*element, index_type);
      trans.invar().add_to_operands(equal_exprt{
        index_exprt{visible, index, array.element_type()},
        index_exprt{assignment.next.value, index, array.element_type()}});
    }
    mixed_initial_reads.emplace(symbol.name, visible);
  }

  symbol.is_lvalue = false;
  symbol.is_state_var = false;
}

exprt verilog_synthesist::rewrite_initial_reads(const exprt &root)
{
  std::unordered_map<const void *, exprt> memo;
  std::function<exprt(const exprt &)> rewrite = [&](const exprt &e) -> exprt
  {
    if(e.id() == ID_nondet_symbol && e.get_bool("initial_value"))
    {
      const auto &id = e.get(ID_identifier);
      const auto mixed = mixed_initial_reads.find(id);
      if(mixed != mixed_initial_reads.end())
        return mixed->second;

      if(e.get_bool("#veval_initial_continuous_read"))
        return symbol_expr(symbol_table_lookup(id), CURRENT);
    }
    if(e.operands().empty())
      return e;
    const auto key = &e.get_sub();
    if(const auto found = memo.find(key); found != memo.end())
      return found->second;
    auto result = e;
    for(std::size_t i = 0; i < e.operands().size(); ++i)
    {
      auto child = rewrite(e.operands()[i]);
      if(&child.read() != &e.operands()[i].read())
        result.operands()[i] = std::move(child);
    }
    memo.emplace(key, result);
    return result;
  };
  return rewrite(root);
}

/*******************************************************************\

Function: verilog_synthesist::synth_assignments

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_assignments(
  const symbolt &symbol,
  curr_or_nextt curr_or_next,
  exprt &new_value,
  exprt &constraints)
{
  if(new_value.is_nil())
    new_value=symbol_expr(symbol, CURRENT);

  // A replace_by_wire RHS predates its fresh identifier. Only that creation
  // path inserts into new_wires, and later procedural writes update source
  // variables, not these auxiliary definitions. Its RHS cannot directly
  // reference itself. Walking it mutably would detach a shared update prefix
  // even when nothing changes, causing quadratic storage for bitwise writes.
  // Keep the original self-reference handling for all other wires, including
  // incompletely assigned combinational variables. Do not use is_auxiliary:
  // this invariant belongs specifically to replace_by_wire in this module.
  if(!symbol.is_lvalue && new_wires.count(symbol.name) == 0)
  {
    post_process_wire(symbol.name, new_value);
  }

  auto lhs = symbol_expr(symbol, curr_or_next);

  DATA_INVARIANT(
    lhs.type() == new_value.type(), "synth_assignments type consistency");

  equal_exprt equality_expr{std::move(lhs), new_value};

  constraints.add_to_operands(std::move(equality_expr));
}

/*******************************************************************\

Function: verilog_synthesist::synth_assignments

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::synth_assignments(transt &trans)
{
  // Interning order can differ between workers. Emit conjunctions in name
  // order, so equivalent module synthesis also has deterministic output.
  const auto ordered = [](const local_symbolst &symbols) {
    std::vector<irep_idt> result(symbols.begin(), symbols.end());
    std::sort(result.begin(), result.end(), [](const auto &a, const auto &b) {
      return a.compare(b) < 0;
    });
    return result;
  };
  for(const auto & it : ordered(local_symbols))
  {
    symbolt &symbol=symbol_table_lookup(it);

    if(symbol.is_lvalue && !symbol.is_macro && symbol.type.id() != ID_integer)
    {
      assignmentt &assignment=assignments[symbol.name];

      if(assignment.is_cycle_local)
        continue; // ignore

      if(continuously_assigned.count(symbol.name))
      {
        if(procedurally_assigned.count(symbol.name))
        {
          synth_mixed_array(symbol, assignment, trans);
          continue;
        }
        // Continuous constraints are already recorded in invars.
        warning().source_location = symbol.location;
        warning() << "Making " << symbol.display_name() << " a wire" << eom;
        symbol.is_lvalue = false;
        demoted_to_wire.insert(symbol.name);
        continue;
      }

      if(assignment.type==event_guardt::COMBINATIONAL)
      {
        warning().source_location = symbol.location;
        warning() << "Making " << symbol.display_name() << " a wire" << eom;
        symbol.is_lvalue = false;
      }

      if(symbol.is_lvalue)
      {
        // only state variables can be initialized

        if(!assignment.init.value.is_nil())
          synth_assignments(symbol, CURRENT,
                            assignment.init.value,
                            trans.op1());

        synth_assignments(symbol, NEXT,
                          assignment.next.value,
                          trans.op2());

        // This is a proper state variable
        symbol.is_state_var = true;
      }
      else
      {
        synth_assignments(symbol, CURRENT,
                          assignment.next.value,
                          trans.invar());
      }
    }
  }

  for(const auto & it : ordered(new_wires))
  {
    symbolt &symbol=symbol_table_lookup(it);
    assignmentt &assignment=assignments[symbol.name];

    DATA_INVARIANT(
      assignment.next.value.is_not_nil(), "must have assignment value");

    synth_assignments(symbol, CURRENT,
                      assignment.next.value,
                      trans.invar());
  }

  if(!mixed_initial_reads.empty() || has_initial_continuous_read)
  {
    trans.init() = rewrite_initial_reads(trans.init());
    trans.invar() = rewrite_initial_reads(trans.invar());
  }

  // post-process initial state predicate to get rid
  // of unnecessary nondet_symbols

  post_process_initial(trans.op1());
}

/*******************************************************************\

Function: verilog_synthesist::current_value

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_synthesist::current_value(
  const value_mapt::mapt &map,
  const symbolt &symbol,
  bool use_previous_assignments) const
{
  if(!symbol.is_lvalue)
  {
    if(use_previous_assignments)
    {
      // see if we have a previous assignment
      auto assignment_it = assignments.find(symbol.name);
      if(assignment_it != assignments.end())
      {
        const exprt &value = (construct == constructt::INITIAL)
                               ? assignment_it->second.init.value
                               : assignment_it->second.next.value;

        if(value.is_not_nil())
          return value; // done
      }
    }

    return symbol_expr(symbol, CURRENT);
  }
  else // latch
  {
    value_mapt::mapt::symbol_mapt::const_iterator it=
      map.symbol_map.find(symbol.name);

    if(it!=map.symbol_map.end())
      return it->second; // found

    if(use_previous_assignments)
    {
      // see if we have a previous assignment
      auto assignment_it = assignments.find(symbol.name);
      if(assignment_it != assignments.end())
      {
        const exprt &value = (construct == constructt::INITIAL)
                               ? assignment_it->second.init.value
                               : assignment_it->second.next.value;

        if(value.is_not_nil())
          return value; // done
      }
    }

    if(
      construct == constructt::ALWAYS || construct == constructt::ALWAYS_FF ||
      construct == constructt::ALWAYS_LATCH ||
      construct == constructt::ALWAYS_COMB)
    {
      return symbol_expr(symbol, CURRENT);
    }
    else if(construct == constructt::INITIAL)
    {
      // Initial state computation, i.e., this is a value _before_ the
      // initial state  -- make it non-deterministic
      exprt result=exprt(ID_nondet_symbol, symbol.type);
      result.set(ID_identifier, symbol.name);
      result.set("initial_value", true);
      if(continuously_assigned.count(symbol.name))
      {
        result.set("#veval_initial_continuous_read", true);
        has_initial_continuous_read = true;
      }
      return result;
    }
    else
    {
      DATA_INVARIANT(false, "unexpected assignment construct");
    }
  }
}

/*******************************************************************\

Function: subexpressions

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void subexpressions(const exprt &expr, std::multiset<exprt> &counters)
{
  counters.insert(expr);

  forall_operands(it, expr)
    subexpressions(*it, counters);
}

/*******************************************************************\

Function: verilog_synthesist::post_process_initial

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::post_process_initial(exprt &constraints)
{
  // look for unused non-determinism constraints

  std::multiset<exprt> counters;

  forall_operands(it, constraints)
    subexpressions(*it, counters);

  Forall_operands(it, constraints)
  {
    if(it->id()==ID_equal && it->operands().size()==2)
    {
      exprt &lhs = to_equal_expr(*it).lhs(), &rhs = to_equal_expr(*it).rhs();

#if 0
      if(lhs.id()==ID_symbol &&
         rhs.id()==ID_nondet_symbol &&
         lhs.get(ID_identifier)==rhs.get(ID_identifier))
#else
      if(lhs.id() == ID_symbol && rhs.id() == ID_nondet_symbol)
#endif
      {
        if(counters.count(rhs)==1)
        {
          // not used elsewhere
          it->set(ID_value, ID_true);
        }
      }
    }
  }
}

/*******************************************************************\

Function: verilog_synthesist::post_process_wire

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_synthesist::post_process_wire(
  const irep_idt &identifier,
  exprt &expr)
{
  // look if wire is used to define wire itself

  Forall_operands(it, expr)
    post_process_wire(identifier, *it);

  if(expr.id() == ID_symbol && expr.get(ID_identifier) == identifier)
  {
    expr.id(ID_nondet_symbol);
  }
}

/*******************************************************************\

Function: verilog_synthesist::convert_module_items

  Inputs:

 Outputs:

 Purpose: Turn the verilog_module_exprt into a transition system
          expression

\*******************************************************************/

transt verilog_synthesist::convert_module_items(const symbolt &symbol)
{
  PRECONDITION(symbol.value.id() == ID_verilog_module);

  const auto &verilog_module = to_verilog_module_expr(symbol.value);

  // clean up
  assignments.clear();
  continuously_assigned.clear();
  procedurally_assigned.clear();
  mixed_initial_reads.clear();
  first_ram_ports.clear();
  has_initial_continuous_read = false;
  invars.clear();

  // Add port-declared symbols to local_symbols, since ANSI-style
  // port declarations do not appear as decl module items.
  // Don't do for $root, which uses input identifiers of its submodules.
  if(symbol.name != verilog_root_module_identifier())
  {
    for(const auto &port : to_module_type(symbol.type).ports())
      local_symbols.insert(port.identifier());
  }

  // now convert the module items

  transt trans{ID_trans, conjunction({}), conjunction({}), conjunction({}),
               symbol.type};

  // first find any default disable iff at this level
  for(const auto &module_item : verilog_module.module_items())
    find_defaults(module_item);

  // now synthesise
  for(const auto &module_item : verilog_module.module_items())
    synth_module_item(module_item, trans);

  synth_assignments(trans);

  for(const auto & it : invars)
    trans.invar().add_to_operands(it);

  trans.invar()=conjunction(trans.invar().operands());
  trans.init()=conjunction(trans.init().operands());
  trans.trans()=conjunction(trans.trans().operands());

#if 0
  // debug
  forall_operands(it, trans.invar())
  {
    error() << "INVAR: " << to_string(*it) << eom;
    warning();
  }

  forall_operands(it, trans.init())
  {
    error() << "INIT: " << to_string(*it) << eom;
    warning();
  }

  forall_operands(it, trans.trans())
  {
    error() << "TRANS: " << to_string(*it) << eom;
    warning();
  }
#endif

  return trans;
}

/*******************************************************************\

Function: verilog_synthesist::synthesis

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

transt verilog_synthesist::synthesis()
{
  symbolt &symbol=symbol_table_lookup(module);

  // done already?
  if(symbol.value.id() == ID_trans)
    return to_trans_expr(symbol.value);
  else
  {
    auto result = convert_module_items(symbol);
    symbol.value = result;
    return result;
  }
}

/*******************************************************************\

Function: verilog_synthesis

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

transt verilog_synthesis(
  symbol_table_baset &symbol_table,
  const irep_idt &module,
  verilog_standardt standard,
  bool ignore_initial,
  bool initial_zero,
  message_handlert &message_handler)
{
  return verilog_synthesis_indexed(
    symbol_table, module, standard, ignore_initial, initial_zero,
    message_handler, {});
}

static transt verilog_synthesis_indexed(
  symbol_table_baset &symbol_table,
  const irep_idt &module,
  verilog_standardt standard,
  bool ignore_initial,
  bool initial_zero,
  message_handlert &message_handler,
  std::shared_ptr<verilog_synthesist::symbol_name_indext> symbol_names)
{
  const namespacet ns(symbol_table);

  verilog_synthesist verilog_synthesis(
    standard,
    ignore_initial,
    initial_zero,
    ns,
    symbol_table,
    module,
    message_handler,
    std::move(symbol_names));

  try
  {
    return verilog_synthesis.synthesis();
  }
  catch(verilog_synthesist::errort error)
  {
    messaget message{message_handler};

    if(error.what().empty())
      message.error();
    else
    {
      message.error().source_location = error.source_location();
      message.error() << error.what() << messaget::eom;
    }

    throw ebmc_errort{};
  }
}

/*******************************************************************\

Function: verilog_synthesis

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_synthesis(
  exprt &expr,
  const irep_idt &module_identifier,
  verilog_standardt standard,
  message_handlert &message_handler,
  const namespacet &ns)
{
  symbol_tablet symbol_table;

  const auto errors_before =
    message_handler.get_message_count(messaget::M_ERROR);

  verilog_synthesist verilog_synthesis(
    standard,
    false,
    false,
    ns,
    symbol_table,
    module_identifier,
    message_handler);

  try
  {
    expr = verilog_synthesis.synth_expr(
      expr, verilog_synthesist::symbol_statet::SYMBOL);
  }

  catch(int e)
  {
    verilog_synthesis.error();
  }

  catch(const char *e)
  {
    verilog_synthesis.error() << e << messaget::eom;
  }

  catch(const std::string &e)
  {
    verilog_synthesis.error() << e << messaget::eom;
  }

  catch(const verilog_typecheck_baset::errort &e)
  {
    if(e.what().empty())
      verilog_synthesis.error();
    else
    {
      verilog_synthesis.error().source_location = e.source_location();
      verilog_synthesis.error() << e.what() << messaget::eom;
    }
  }

  return message_handler.get_message_count(messaget::M_ERROR) != errors_before;
}
