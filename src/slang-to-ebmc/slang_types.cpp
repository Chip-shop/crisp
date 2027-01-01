#include <util/arith_tools.h>
#include <util/mathematical_types.h>

#include <slang/ast/types/NetType.h>
#include <slang/syntax/AllSyntax.h>
#include <slang/syntax/SyntaxPrinter.h>
#include <verilog/aval_bval_encoding.h>
#include <verilog/verilog_bits.h>

#include "slang_expr.h"

#include <bit>

namespace slang_to_ebmc
{
const DeclaredType &
type_lowerert::alias_target(const TypeAliasType &alias) const
{
  const auto parameter = ctx.scratch.type_parameters.find(&alias);
  return parameter == ctx.scratch.type_parameters.end() ? alias.targetType
                                                       : *parameter->second;
}

size_t type_lowerert::tag_bits(const Type &type)
{
  const auto &c = type.getCanonicalType();
  if(const auto *packed = c.as_if<PackedUnionType>())
    return packed->tagBits;
  return std::max<size_t>(
    1, std::bit_width(c.as<UnpackedUnionType>().fields.size() - 1));
}

static typet integral_bits(const Type &c, bool four_state)
{
  auto bits = c.isSigned() ? typet{signedbv_typet{c.getBitWidth()}}
                           : typet{unsignedbv_typet{c.getBitWidth()}};
  return four_state && c.isFourState() ? make_four_valued(bits) : bits;
}

typet type_lowerert::type(
  const Type &t,
  SourceLocation at,
  const ValueSymbol *decl,
  bool storage,
  const syntax::DataTypeSyntax *target) const
{
  if(t.isVirtualInterfaceOrArray())
    ctx.gap(at, "virtual interface");
  if(t.kind == SymbolKind::TypeAlias && !ctx.identifiers.count(&t))
    ctx.gap(at, "unregistered typedef");
  // A typedef name stands for its target as written (1800-2017 6.18): keep
  // the target's keyword (logic, reg, ...) and ranges, as native does, down
  // to the element type of an array alias.
  if(!target && decl)
  {
    target = decl->getDeclaredType()->getTypeSyntax();
    // Packed fields carry their resolved type directly. The parent of
    // the declarator retains the keyword shared by that field group.
    if(
      !target && decl->kind == SymbolKind::Field && decl->getSyntax() &&
      decl->getSyntax()->parent)
      if(
        const auto *group =
          decl->getSyntax()->parent->as_if<syntax::StructUnionMemberSyntax>())
        target = group->type.get();
    if(!target && decl->getParentScope())
      if(const auto *sub =
           decl->getParentScope()->asSymbol().as_if<SubroutineSymbol>();
         sub && sub->returnValVar == decl)
        target = sub->declaredReturnType.getTypeSyntax();
  }
  for(const Type *alias = &t;
      target && target->kind == syntax::SyntaxKind::NamedType &&
      alias->kind == SymbolKind::TypeAlias;)
  {
    const auto &aliased = alias_target(alias->as<TypeAliasType>());
    target = aliased.getTypeSyntax();
    alias = &aliased.getType();
  }
  const auto &c = t.getCanonicalType();
  if(ctx.semantics.four_state && (c.isTaggedUnion() || c.isUnpackedUnion()))
    ctx.gap(at, "tagged or unpacked union with --four-state");
  if(c.isString() && decl && decl->kind == SymbolKind::Parameter)
    return typet{ID_verilog_string};
  if(const auto *fp = c.as_if<FloatingType>();
     fp && decl && decl->kind == SymbolKind::Parameter)
  {
    if(fp->floatKind == FloatingType::Real)
      return verilog_real_typet{}.lower();
    if(fp->floatKind == FloatingType::RealTime)
      return verilog_realtime_typet{}.lower();
  }
  if(const auto *enumeration = c.as_if<EnumType>())
  {
    const auto found = ctx.identifiers.find(enumeration);
    if(found == ctx.identifiers.end())
      ctx.gap(at, "unregistered enum type");
    const auto &base = enumeration->baseType.getCanonicalType();
    if(
      base.as_if<ScalarType>() && !ctx.semantics.multi_clock &&
      !ctx.semantics.four_state)
      ctx.recovery.widen(at, "scalar enum base");
    auto result = type(base, at, nullptr, false);
    if(const auto *vector = base.as_if<PackedArrayType>())
    {
      if(
        result.id() != ID_signedbv && result.id() != ID_unsignedbv &&
        !is_four_valued(result))
        ctx.gap(at, "multidimensional enum base");
      auto &v = to_verilog_vector_type(result);
      v.increasing(!vector->range.isDescending());
      v.offset(vector->range.lower());
      if(base.isFourState())
        result.set(ID_C_verilog_vector_type, ID_verilog_logic);
    }
    result.set(ID_C_verilog_type, ID_verilog_enum);
    result.set(ID_C_identifier, found->second);
    return result;
  }
  if(c.isTaggedUnion())
  {
    // The tag is the declaration index in the high bits. Unpacked unions
    // use the same internal layout, with room for the largest payload.
    size_t width = 0;
    for(const auto &field : c.as<Scope>().membersOfType<FieldSymbol>())
    {
      ctx.check_attributes(field);
      if(field.getType().isVoid())
        continue;
      if(!field.getType().isFixedSize() || field.getInitializer())
        ctx.gap(field.location, "dynamic or initialized tagged member");
      const auto member = type(field.getType(), field.location, &field);
      width = std::max(width, numeric_cast_v<size_t>(verilog_bits(member)));
    }
    width += tag_bits(c);
    return c.isSigned() ? typet{signedbv_typet{width}}
                        : typet{unsignedbv_typet{width}};
  }
  if(c.isStruct() || c.isUnion())
  {
    const auto *u = c.as_if<PackedUnionType>();
    if(u && u->isSoft)
      ctx.gap(at, "unsupported aggregate");
    struct_union_typet::componentst fields;
    bitwidth_t widest = 0;
    for(const auto &field : c.as<Scope>().membersOfType<FieldSymbol>())
    {
      ctx.check_attributes(field);
      if(field.getInitializer())
        ctx.gap(field.location, "field initializer");
      if(c.isUnpackedUnion() && !field.getType().isIntegral())
        ctx.gap(field.location, "nonintegral unpacked union field");
      auto &component = fields.emplace_back();
      component.set_name(std::string(field.name));
      component.set_base_name(component.get_name());
      component.type() = type(field.getType(), field.location, &field, false);
      component.add_source_location() = location(ctx.sources, field.location);
      // Native bit-vector conversion uses the first member as storage.
      // Keep every bit even when a narrower alias was declared first.
      if(c.isUnpackedUnion() && field.getType().getBitWidth() > widest)
      {
        widest = field.getType().getBitWidth();
        std::swap(fields.front(), fields.back());
      }
    }
    // A packed record is a single integral value. A four-state member
    // makes the entire word four-state (1800-2017 7.2.1).
    if(ctx.semantics.four_state && c.isIntegral())
      return integral_bits(c, true);
    struct_union_typet result{
      c.isStruct() ? ID_struct : ID_union, std::move(fields)};
    if(c.isIntegral())
      result.set(ID_packed, true);
    if(c.isSigned())
    {
      ctx.recovery.widen(at, "signed packed aggregate");
      result.set(ID_signed, true);
    }
    return storage && !ctx.semantics.four_state
             ? make_two_valued(std::move(result))
             : typet{result};
  }
  const auto *packed = c.as_if<PackedArrayType>();
  const auto *unpacked = c.as_if<FixedSizeUnpackedArrayType>();
  if(
    unpacked ||
    (packed &&
     (packed->elementType.isPackedArray() || packed->elementType.isStruct() ||
      packed->elementType.isEnum() || packed->elementType.isUnion())))
  {
    if(!unpacked && ctx.semantics.four_state)
      return integral_bits(c, true);
    const auto &element =
      unpacked ? unpacked->elementType : packed->elementType;
    const auto range = c.getFixedRange();
    return verilog_array_typet{
      unpacked ? ID_verilog_unpacked_array : ID_verilog_packed_array,
      type(element, at, decl, storage, target),
      range.width(),
      range.lower(),
      !range.isDescending()};
  }
  const auto *predefined = c.as_if<PredefinedIntegerType>();
  if(
    !predefined && !c.as_if<ScalarType>() &&
    !(packed && packed->elementType.getCanonicalType().as_if<ScalarType>()))
    ctx.gap(at, "type " + t.toString());

  const auto width = c.getBitWidth();
  auto bits = integral_bits(c, ctx.semantics.four_state);
  const auto *written = target;
  using K = syntax::SyntaxKind;
  const auto keyword = written ? written->kind : K::Unknown;
  const auto *header = written && written->parent
                         ? written->parent->as_if<syntax::NetPortHeaderSyntax>()
                         : nullptr;
  const bool explicit_wire =
    header && header->netType.kind == parsing::TokenKind::WireKeyword;
  const auto *implicit =
    written ? written->as_if<syntax::ImplicitTypeSyntax>() : nullptr;
  const bool inferred_parameter =
    decl && decl->kind == SymbolKind::Parameter &&
    (!written || (implicit && implicit->dimensions.empty()));
  if(
    packed && (decl || target || ctx.semantics.four_state) &&
    !inferred_parameter)
  {
    auto &vector = to_verilog_vector_type(bits);
    vector.increasing(!packed->range.isDescending());
    vector.offset(packed->range.lower());
    if(keyword == K::LogicType)
      bits.set(ID_C_verilog_vector_type, ID_verilog_logic);
    else if(keyword == K::RegType)
      bits.set(ID_C_verilog_vector_type, ID_reg);
    else if(explicit_wire)
      bits.set(ID_C_verilog_vector_type, ID_wire);
    else if(keyword == K::ImplicitType || !written)
    {
      bits.set(ID_C_implicit, true);
    }
  }
  else if(predefined && (decl || target) && !inferred_parameter)
  {
    static const irep_idt names[] = {
      ID_verilog_shortint,
      ID_verilog_int,
      ID_verilog_longint,
      ID_verilog_byte,
      ID_integer,
      ID_verilog_time};
    bits.set(ID_C_verilog_type, names[predefined->integerKind]);
  }
  else if(!packed && (decl || target) && c.isFourState())
  {
    bits.set(ID_C_verilog_type, explicit_wire ? ID_wire : ID_verilog_logic);
    if(keyword == K::RegType)
      bits.set(ID_C_verilog_vector_type, ID_reg);
  }

  if(
    storage && width == 1 && !c.isSigned() && !packed &&
    !(ctx.semantics.four_state && c.isFourState()))
    bits = make_two_valued(std::move(bits));
  return bits;
}

exprt type_lowerert::literal(const SVInt &n, const typet &t, SourceLocation at)
  const
{
  if(t.id() == ID_verilog_signedbv || t.id() == ID_verilog_unsignedbv)
  {
    const auto width = to_bitvector_type(t).get_width();
    const auto bits = n.resize(width);
    std::string digits;
    digits.reserve(width);
    for(auto i = width; i > 0; --i)
      digits += bits[int(i - 1)].toChar();
    return constant_exprt{digits, t};
  }
  if(n.hasUnknown())
    ctx.gap(at, "X/Z literal");
  mp_integer value = 0;
  for(unsigned i = n.getBitWidth(); i > 0; --i)
  {
    value *= 2;
    if(bool(n[int(i - 1)]))
      value += 1;
  }
  return from_integer(value, t);
}

// Native retains the written range and parameter expressions alongside the
// evaluated type and value. These nodes carry the parser's lexical scope.
std::optional<exprt> type_lowerert::written_identifier(
  const syntax::ExpressionSyntax &id,
  bool function,
  bool assertion) const
{
  if(!current.module_source)
    return {};
  const std::string name{id.getFirstToken().valueText()};
  // A written bound names the declaring lexical scope. In particular
  // a genvar is declared in the loop header, outside its named body.
  const Symbol *declaration = nullptr;
  for(const auto *scope = current.scope; scope;
      scope = scope->asSymbol().getParentScope())
  {
    declaration = scope->find(name);
    if(declaration || scope->asSymbol().kind == SymbolKind::InstanceBody)
      break;
  }
  // A name the module does not declare may be a compilation-unit item. Native
  // scopes it as $unit::<name>; a module-level declaration shadows it.
  if(!declaration && !function)
    for(const auto *unit : ctx.compilation.getCompilationUnits())
      if(const auto *item = unit->find(name))
      {
        exprt ref{ID_verilog_identifier};
        ref.set(ID_base_name, name);
        ref.set(ID_scope, "$unit::" + name);
        if(assertion)
        {
          auto it = ctx.identifiers.find(item);
          if(it == ctx.identifiers.end())
            return {};
          ref.set(ID_preresolved, it->second);
        }
        return ref;
      }
  if(function && (!declaration || declaration->kind != SymbolKind::Subroutine))
    return {};
  std::string scoped = function ? name + "." : name;
  for(const auto *site = declaration ? declaration->getSyntax() : nullptr;
      site && site != current.module_source;
      site = site->parent.get())
  {
    if(const auto *block = site->as_if<syntax::GenerateBlockSyntax>();
       block && block->beginName)
      scoped = std::string(block->beginName->name.valueText()) + "." + scoped;
    if(const auto *sub = site->as_if<syntax::FunctionDeclarationSyntax>();
       sub && !function)
      scoped = std::string(sub->prototype->name->getLastToken().valueText()) +
               "." + scoped;
  }
  exprt ref{ID_verilog_identifier};
  ref.set(ID_base_name, name);
  ref.set(
    ID_scope,
    std::string(current.module_source->header->name.valueText()) + "." +
      scoped);
  if(assertion)
  {
    if(!declaration)
      return {};
    if(
      declaration->kind == SymbolKind::Property ||
      declaration->kind == SymbolKind::Sequence)
      ref.set(ID_scope, id2string(ref.get(ID_scope)) + ".");
    auto *param = declaration->as_if<ParameterSymbol>();
    if(!param || !param->isFromGenvar())
    {
      auto it = ctx.identifiers.find(declaration);
      if(it == ctx.identifiers.end())
        return {};
      ref.set(ID_preresolved, it->second);
    }
  }
  return ref;
}

// Untyped declaration records keep the literal tokens without trivia.
exprt type_lowerert::written_literal(const syntax::ExpressionSyntax &expr)
{
  exprt number{ID_constant};
  number.set(
    ID_value,
    syntax::SyntaxPrinter{}.setIncludeTrivia(false).print(expr).str());
  return number;
}

std::optional<exprt>
type_lowerert::written_constant(const syntax::ExpressionSyntax &expr) const
{
  using K = syntax::SyntaxKind;
  if(const auto *parens = expr.as_if<syntax::ParenthesizedExpressionSyntax>())
    return written_constant(*parens->expression);
  if(expr.kind == K::IntegerLiteralExpression)
    return written_literal(expr);
  if(expr.kind == K::UnaryMinusExpression)
  {
    const auto &neg = expr.as<syntax::PrefixUnaryExpressionSyntax>();
    if(auto value = written_constant(*neg.operand))
    {
      exprt result{ID_unary_minus};
      result.add_to_operands(std::move(*value));
      return result;
    }
    return {};
  }
  if(expr.kind == K::IdentifierName)
    return written_identifier(expr, false);
  if(const auto *invoke = expr.as_if<syntax::InvocationExpressionSyntax>())
  {
    if(!invoke->arguments || invoke->left->kind != K::IdentifierName)
      return {};
    auto callee = written_identifier(*invoke->left, true);
    if(!callee)
      return {};
    verilog_function_callt result;
    result.function() = std::move(*callee);
    for(const auto *arg : invoke->arguments->parameters)
    {
      const auto *ordinary = arg->as_if<syntax::OrderedArgumentSyntax>();
      const auto *property =
        ordinary ? ordinary->expr->as_if<syntax::SimplePropertyExprSyntax>()
                 : nullptr;
      const auto *sequence =
        property ? property->expr->as_if<syntax::SimpleSequenceExprSyntax>()
                 : nullptr;
      if(!sequence || sequence->repetition)
        return {};
      auto value = written_constant(*sequence->expr);
      if(!value)
        return {};
      result.arguments().push_back(std::move(*value));
    }
    return result;
  }
  if(
    expr.kind == K::AddExpression || expr.kind == K::SubtractExpression ||
    expr.kind == K::MultiplyExpression || expr.kind == K::DivideExpression ||
    expr.kind == K::PowerExpression ||
    expr.kind == K::LogicalShiftRightExpression)
  {
    const auto &binary = expr.as<syntax::BinaryExpressionSyntax>();
    auto lhs = written_constant(*binary.left);
    auto rhs = written_constant(*binary.right);
    if(lhs && rhs)
    {
      exprt result{
        expr.kind == K::AddExpression                 ? ID_plus
        : expr.kind == K::SubtractExpression          ? ID_minus
        : expr.kind == K::PowerExpression             ? ID_power
        : expr.kind == K::DivideExpression            ? ID_div
        : expr.kind == K::LogicalShiftRightExpression ? ID_lshr
                                                      : ID_mult};
      result.operands() = {std::move(*lhs), std::move(*rhs)};
      return result;
    }
  }
  return {};
}

std::optional<typet> type_lowerert::declaration_type(
  const syntax::DataTypeSyntax *written,
  bool wire_port) const
{
  if(!written)
    return {};
  if(const auto *spec = written->as_if<syntax::EnumTypeSyntax>())
  {
    auto name = ctx.design.block_ids.find(spec);
    // A plain `int` base is the default; native's parser records it as nil.
    const auto *atom =
      spec->baseType ? spec->baseType->as_if<syntax::IntegerTypeSyntax>()
                     : nullptr;
    const bool plain_int = atom && atom->kind == syntax::SyntaxKind::IntType &&
                           !atom->signing && atom->dimensions.empty();
    auto base = spec->baseType && !plain_int
                  ? declaration_type(spec->baseType)
                  : std::optional<typet>{typet{ID_nil}};
    if(!base && spec->baseType && !plain_int)
      base = evaluated_enum_base(*spec);
    if(!base || name == ctx.design.block_ids.end() || !spec->dimensions.empty())
      ctx.gap(spec->sourceRange().start(), "enum declaration");
    verilog_enum_typet result{
      std::move(*base), verilog_enum_typet::enum_namest{}};
    result.set(ID_base_name, name->second);
    result.set(ID_verilog_scope_prefix, current.lexical_prefix);
    for(const auto *member : spec->members)
    {
      const auto it = ctx.scratch.enumerators.find({current.prefix, member});
      const auto first = result.enum_names().size();
      auto add_name = [&](std::string_view label)
      {
        auto &entry = result.enum_names().emplace_back();
        entry.base_name(std::string(label));
        entry.set(ID_verilog_scope_prefix, current.lexical_prefix);
        entry.value() = nil_exprt{};
      };
      if(member->dimensions.empty())
        add_name(member->name.valueText());
      else
      {
        if(it == ctx.scratch.enumerators.end())
          ctx.gap(member->sourceRange().start(), "unresolved enum range");
        if(!ctx.semantics.four_state)
          ctx.recovery.widen(
            member->sourceRange().start(), "ranged enumerator");
        for(const auto *label : it->second)
          add_name(label->name);
      }
      // Only the first expanded label takes the written initializer.
      auto &entry = result.enum_names()[first];
      if(member->initializer)
      {
        // A written constant is kept as written, as native does.
        const auto &init = *member->initializer->expr;
        if(auto value = written_constant(init))
          entry.value() = std::move(*value);
        else
        {
          // Any other initializer used to send the whole design to native.
          // An enumerator not declared for this scope keeps the plain gap.
          if(it == ctx.scratch.enumerators.end())
            ctx.gap(member->sourceRange().start(), "enum initializer");
          if(!ctx.semantics.multi_clock && !ctx.semantics.four_state)
            ctx.recovery.widen(
              member->sourceRange().start(), "enum initializer");
          const auto &evaluated = it->second.front()->getValue();
          if(!evaluated.isInteger())
            ctx.gap(member->sourceRange().start(), "noninteger enum value");
          exprt number{ID_constant};
          if(init.kind == syntax::SyntaxKind::IntegerVectorExpression)
          {
            // A sized literal keeps its source spelling, as native does.
            number = written_literal(init);
          }
          else
          {
            // Otherwise slang's evaluated value for this elaboration, as a
            // sized literal of its own width and signedness.
            auto bits = evaluated.integer();
            const bool is_signed = bits.isSigned();
            bits.setSigned(false);
            number.set(
              ID_value,
              std::to_string(bits.getBitWidth()) +
                (is_signed ? "'sb" : "'b") +
                bits.toString(LiteralBase::Binary, false));
            number.set("#slang_evaluated", true);
          }
          entry.value() = std::move(number);
        }
      }
    }
    return result;
  }
  if(const auto *named = written->as_if<syntax::NamedTypeSyntax>())
  {
    const auto *name = named->name.get();
    const auto *qualified = name->as_if<syntax::ScopedNameSyntax>();
    if(
      qualified &&
      qualified->separator.kind == parsing::TokenKind::DoubleColon &&
      qualified->left->kind == syntax::SyntaxKind::IdentifierName &&
      ctx.compilation.getPackage(qualified->left->getFirstToken().valueText()))
      name = qualified->right;
    const auto *id = name->as_if<syntax::IdentifierNameSyntax>();
    const auto *sel = name->as_if<syntax::IdentifierSelectNameSyntax>();
    if(!id && !sel)
      ctx.gap(written->sourceRange().start(), "qualified typedef");
    const std::string base{name->getFirstToken().valueText()};
    typet result = verilog_typedef_typet{base};
    if(qualified)
    {
      const std::string package{qualified->left->getFirstToken().valueText()};
      result.set(ID_scope, package + "::" + base);
      result =
        type_with_subtypest{ID_verilog_package_scope, {typet{package}, result}};
    }
    else
    {
      // Resolve a nested generate scope as for a written range.
      const auto ref = written_identifier(*name, false);
      if(!ref)
        ctx.gap(written->sourceRange().start(), "unresolved typedef");
      result.set(ID_scope, ref->get(ID_scope));
    }
    if(sel)
    {
      const auto widen = [&]
      {
        if(!ctx.semantics.multi_clock && !ctx.semantics.four_state)
          ctx.recovery.widen(
            written->sourceRange().start(), "packed array of typedef");
      };
      for(auto i = sel->selectors.size(); i != 0; --i)
      {
        const auto *selector = sel->selectors[i - 1]->selector;
        if(!selector || selector->kind != syntax::SyntaxKind::SimpleRangeSelect)
          ctx.gap(written->sourceRange().start(), "packed array of typedef");
        const auto &bounds = selector->as<syntax::RangeSelectSyntax>();
        exprt values;
        for(const auto *bound : {bounds.left.get(), bounds.right.get()})
        {
          auto value = written_constant(*bound);
          if(!value)
          {
            // The resolved declarator carries the elaborated range.
            widen();
            return {};
          }
          values.add_to_operands(std::move(*value));
        }
        result = typet{ID_verilog_packed_array, std::move(result)};
        result.add(ID_range) = std::move(values);
      }
      widen();
    }
    return result;
  }
  if(const auto *record = written->as_if<syntax::StructUnionTypeSyntax>())
  {
    if(record->taggedOrSoft.kind == parsing::TokenKind::TaggedKeyword)
      return {}; // The resolved declarator already carries the encoded type.
    if(!record->taggedOrSoft && !record->dimensions.empty())
    {
      if(!ctx.semantics.four_state)
        ctx.recovery.widen(
          record->sourceRange().start(), "packed array of a record");
      return {};
    }
    if(record->taggedOrSoft)
      ctx.gap(record->sourceRange().start(), "aggregate declaration");
    typet result{
      record->kind == syntax::SyntaxKind::StructType ? ID_struct : ID_union};
    if(record->packed)
      result.set(ID_packed, true);
    if(record->signing.kind == parsing::TokenKind::SignedKeyword)
      result.set(ID_signed, true);
    auto &fields = result.add(ID_declaration_list).get_sub();
    bool resolved = false;
    for(const auto *group : record->members)
    {
      auto raw = declaration_type(group->type);
      if(!group->attributes.empty() || group->randomQualifier)
        ctx.gap(group->sourceRange().start(), "field declaration");
      verilog_declt field;
      // A field range can contain e.g. pkg::Width. Keep the complete
      // elaborated record on the declarator if the written form cannot
      // represent a bound. Still validate every remaining member.
      if(raw)
        field.type() = std::move(*raw);
      else if(
        group->type->as_if<syntax::IntegerTypeSyntax>() ||
        group->type->as_if<syntax::NamedTypeSyntax>())
        resolved = true;
      else
        ctx.gap(group->sourceRange().start(), "field declaration");
      for(const auto *name : group->declarators)
      {
        if(name->initializer)
          ctx.gap(name->sourceRange().start(), "field initializer");
        if(!name->dimensions.empty())
        {
          // The resolved field type already includes its unpacked ranges.
          if(!ctx.semantics.four_state)
            ctx.recovery.widen(name->sourceRange().start(), "field dimensions");
          return {};
        }
        verilog_declaratort d;
        d.id(ID_declarator);
        d.type() = typet{ID_nil};
        d.set(ID_base_name, std::string(name->name.valueText()));
        d.set(ID_scope, current.lexical_prefix);
        field.declarators().push_back(std::move(d));
      }
      fields.push_back(std::move(field));
    }
    if(resolved)
      return {};
    return result;
  }
  if(written->kind == syntax::SyntaxKind::IntType)
    return typet{ID_verilog_int};
  if(written->kind == syntax::SyntaxKind::IntegerType)
    return typet{ID_verilog_integer};
  const auto *integer = written->as_if<syntax::IntegerTypeSyntax>();
  const auto *implicit = written->as_if<syntax::ImplicitTypeSyntax>();
  if(!integer && !implicit)
    return {};
  using K = syntax::SyntaxKind;
  if(
    integer && written->kind != K::RegType && written->kind != K::LogicType &&
    written->kind != K::BitType && written->kind != K::LongIntType)
    return {};
  typet raw{
    written->kind == K::LongIntType ? ID_verilog_longint
    : implicit                      ? (wire_port ? ID_wire : ID_nil)
    : written->kind == K::RegType   ? ID_reg
    : written->kind == K::BitType   ? ID_verilog_bit
                                    : ID_verilog_logic};
  const auto signing = integer ? integer->signing : implicit->signing;
  if(signing)
    raw = typet{
      signing.kind == parsing::TokenKind::SignedKeyword ? ID_signed
                                                        : ID_unsigned,
      std::move(raw)};
  const auto &dimensions = integer ? integer->dimensions : implicit->dimensions;
  for(auto i = dimensions.size(); i != 0; --i)
  {
    const auto &specifier = dimensions[i - 1]->specifier;
    const auto *range =
      specifier ? specifier->as_if<syntax::RangeDimensionSpecifierSyntax>()
                : nullptr;
    if(!range || range->selector->kind != K::SimpleRangeSelect)
      return {};
    const auto &bounds = range->selector->as<syntax::RangeSelectSyntax>();
    exprt values;
    for(const auto *bound : {bounds.left.get(), bounds.right.get()})
    {
      auto value = written_constant(*bound);
      if(!value)
        return {};
      values.add_to_operands(std::move(*value));
    }
    raw = typet{ID_verilog_packed_array, std::move(raw)};
    raw.add(ID_range) = std::move(values);
  }
  return raw;
}

std::optional<typet>
type_lowerert::evaluated_enum_base(const syntax::EnumTypeSyntax &spec) const
{
  const auto it = ctx.scratch.enum_bases.find({current.prefix, &spec});
  if(it == ctx.scratch.enum_bases.end())
    return {};
  const auto *integer =
    spec.baseType ? spec.baseType->as_if<syntax::IntegerTypeSyntax>() : nullptr;
  using K = syntax::SyntaxKind;
  if(
    !integer ||
    (integer->kind != K::RegType && integer->kind != K::LogicType &&
     integer->kind != K::BitType) ||
    integer->dimensions.size() != 1)
    return {};
  const auto *dim = integer->dimensions[0]->specifier;
  const auto *range_spec =
    dim ? dim->as_if<syntax::RangeDimensionSpecifierSyntax>() : nullptr;
  if(
    !range_spec || !range_spec->selector ||
    range_spec->selector->kind != K::SimpleRangeSelect)
    return {};
  const auto &canonical = it->second->baseType.getCanonicalType();
  const auto *vector = canonical.as_if<PackedArrayType>();
  if(!vector || !vector->elementType.getCanonicalType().as_if<ScalarType>())
    return {};
  if(!ctx.semantics.four_state)
    ctx.recovery.widen(spec.sourceRange().start(), "enum declaration");
  typet raw{
    integer->kind == K::RegType   ? ID_reg
    : integer->kind == K::BitType ? ID_verilog_bit
                                  : ID_verilog_logic};
  if(integer->signing)
    raw = typet{
      integer->signing.kind == parsing::TokenKind::SignedKeyword ? ID_signed
                                                                 : ID_unsigned,
      std::move(raw)};
  auto bound = [](int32_t v) -> exprt
  {
    const auto magnitude =
      v < 0 ? -static_cast<int64_t>(v) : static_cast<int64_t>(v);
    exprt number{ID_constant};
    number.set(ID_value, std::to_string(magnitude));
    if(v >= 0)
      return number;
    exprt neg{ID_unary_minus};
    neg.add_to_operands(std::move(number));
    return neg;
  };
  exprt values;
  values.add_to_operands(bound(vector->range.left));
  values.add_to_operands(bound(vector->range.right));
  raw = typet{ID_verilog_packed_array, std::move(raw)};
  raw.add(ID_range) = std::move(values);
  return raw;
}
} // namespace slang_to_ebmc
