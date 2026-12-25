#include "circuit.hpp"

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <limits>
#include <optional>
#include <stdexcept>
#include <string_view>
#include <unordered_map>
#include <utility>

namespace crisp::ic3 {
namespace fs = std::filesystem;

std::shared_ptr<aiger> new_circuit() { return {::aiger_init(), ::aiger_reset}; }

std::shared_ptr<aiger> read_circuit(const fs::path& path) {
    auto circuit = new_circuit();
    if (const char* error = ::aiger_open_and_read_from_file(circuit.get(), path.c_str()))
        throw std::runtime_error(path.string() + ": " + error);
    return circuit;
}

void write_circuit(aiger& circuit, const fs::path& path) {
    if (const char* error = ::aiger_check(&circuit)) throw std::runtime_error(path.string() + ": " + error);
    if (!::aiger_open_and_write_to_file(&circuit, path.c_str())) throw std::runtime_error("cannot write " + path.string());
}

std::vector<unsigned> bad_states(const aiger& circuit) {
    const bool old = !circuit.num_bad && !circuit.num_constraints && !circuit.num_justice && !circuit.num_fairness;
    const auto* symbols = old ? circuit.outputs : circuit.bad;
    std::vector<unsigned> result;
    for (unsigned i = 0; i < (old ? circuit.num_outputs : circuit.num_bad); ++i) result.push_back(symbols[i].lit);
    return result;
}

std::vector<unsigned> gate_order(const aiger& circuit) {
    std::vector<unsigned> gate(std::size_t(circuit.maxvar) + 1), order; // gate: by variable, 1 + the index
    for (unsigned i = 0; i < circuit.num_ands; ++i) gate.at(circuit.ands[i].lhs >> 1) = i + 1;
    std::vector<char> done(circuit.num_ands), open(circuit.num_ands);
    order.reserve(circuit.num_ands);
    std::vector<unsigned> stack;
    for (unsigned root = 0; root < circuit.num_ands; ++root)
        for (stack.push_back(root); !stack.empty();) {
            const auto i = stack.back();
            const auto before = stack.size();
            if (!done[i])
                for (const auto lit : {circuit.ands[i].rhs0, circuit.ands[i].rhs1})
                    if (const auto next = gate.at(lit >> 1); next && !done[next - 1]) stack.push_back(next - 1);
            if (stack.size() > before) {
                if (std::exchange(open[i], true)) throw std::runtime_error("the circuit has a cycle of gates");
                continue;
            }
            stack.pop_back();
            if (!std::exchange(done[i], true)) order.push_back(i);
        }
    return order;
}

void Builder::copy(const aiger& from, std::vector<unsigned>& value) const {
    const auto of = [&](unsigned lit) { return value.at(lit >> 1) ^ (lit & 1); };
    for (const auto i : gate_order(from)) value.at(from.ands[i].lhs >> 1) = land(of(from.ands[i].rhs0), of(from.ands[i].rhs1));
}

bool is_invariant(const aiger& certificate) { return !certificate.num_latches && !certificate.num_bad; }

std::vector<unsigned> add_invariant(const Builder& to, const aiger& model, const aiger& certificate,
                                    const std::vector<unsigned>& latches, const std::vector<unsigned>& inputs) {
    constexpr auto none = std::numeric_limits<unsigned>::max();
    std::vector<unsigned> value(std::size_t(certificate.maxvar) + 1, none);
    value[0] = 0;
    // By the symbol `= LITERAL', or by position if there is no such symbol.
    const auto number = [](const aiger_symbol& symbol) -> std::optional<unsigned long> {
        const std::string_view name = symbol.name ? symbol.name : "";
        if (name.size() < 3 || name.size() > 12 || name.substr(0, 2) != "= " ||
            name.find_first_not_of("0123456789", 2) != name.npos) return std::nullopt;
        return std::stoul(std::string(name.substr(2)));
    };
    bool named = false;
    for (unsigned i = 0; i < certificate.num_inputs; ++i) named |= number(certificate.inputs[i]).has_value();
    for (unsigned i = 0; i < certificate.num_latches; ++i) named |= number(certificate.latches[i]).has_value();
    std::vector<unsigned> counterpart(named ? std::size_t(model.maxvar) + 1 : 0, none);
    if (named) {
        for (unsigned i = 0; i < model.num_latches; ++i) counterpart.at(model.latches[i].lit >> 1) = latches.at(i);
        for (unsigned i = 0; i < model.num_inputs; ++i) counterpart.at(model.inputs[i].lit >> 1) = inputs.at(i);
    }
    const auto place = [&](const aiger_symbol* symbols, unsigned count, const std::vector<unsigned>& own) {
        if (!named && count != own.size())
            throw std::runtime_error("the certificate has " + std::to_string(count) + " inputs or latches instead of " +
                                     std::to_string(own.size()));
        for (unsigned i = 0; i < count; ++i) {
            const auto lit = number(symbols[i]);
            if (!named) value.at(symbols[i].lit >> 1) = own[i];
            else if (lit && *lit / 2 < counterpart.size() && counterpart[*lit / 2] != none)
                value.at(symbols[i].lit >> 1) = counterpart[*lit / 2] ^ (*lit & 1);
        }
    };
    const bool invariant = is_invariant(certificate);
    place(certificate.inputs, certificate.num_inputs, invariant ? latches : inputs);
    if (!invariant) place(certificate.latches, certificate.num_latches, latches);
    // Only the gates that the invariant depends on are needed, and only for these the inputs have to be known.
    std::vector<unsigned> roots;
    if (invariant) for (unsigned i = 0; i < certificate.num_outputs; ++i) roots.push_back(certificate.outputs[i].lit);
    else for (const auto lit : bad_states(certificate)) roots.push_back(lit ^ 1);
    std::vector<char> needed(value.size());
    for (const auto root : roots) needed.at(root >> 1) = true;
    const auto order = gate_order(certificate);
    for (auto i = order.rbegin(); i != order.rend(); ++i)
        if (const auto& gate = certificate.ands[*i]; needed[gate.lhs >> 1]) needed[gate.rhs0 >> 1] = needed[gate.rhs1 >> 1] = true;
    const auto of = [&](unsigned lit) {
        if (value.at(lit >> 1) == none) throw std::runtime_error("the certificate depends on something that the model does not have");
        return value[lit >> 1] ^ (lit & 1);
    };
    const auto key = [](unsigned a, unsigned b) { return std::uint64_t(std::max(a, b)) << 32 | std::min(a, b); };
    std::unordered_map<std::uint64_t, unsigned> gates; // by their inputs
    for (unsigned i = 0; i < to.aig->num_ands; ++i) gates.emplace(key(to.aig->ands[i].rhs0, to.aig->ands[i].rhs1), to.aig->ands[i].lhs);
    for (const auto i : order) {
        const auto& gate = certificate.ands[i];
        if (!needed[gate.lhs >> 1]) continue;
        const auto a = of(gate.rhs0), b = of(gate.rhs1);
        const auto known = gates.find(key(a, b));
        if (known == gates.end()) gates.emplace(key(a, b), value[gate.lhs >> 1] = to.land(a, b));
        else value[gate.lhs >> 1] = known->second;
    }
    for (auto& root : roots) root = of(root);
    return roots;
}

std::shared_ptr<aiger> copy(const aiger& model) {
    auto result = new_circuit();
    for (unsigned i = 0; i < model.num_inputs; ++i) ::aiger_add_input(result.get(), model.inputs[i].lit, model.inputs[i].name);
    for (unsigned i = 0; i < model.num_latches; ++i) {
        const auto& latch = model.latches[i];
        ::aiger_add_latch(result.get(), latch.lit, latch.next, latch.name);
        ::aiger_add_reset(result.get(), latch.lit, latch.reset);
    }
    for (unsigned i = 0; i < model.num_ands; ++i)
        ::aiger_add_and(result.get(), model.ands[i].lhs, model.ands[i].rhs0, model.ands[i].rhs1);
    for (unsigned i = 0; i < model.num_constraints; ++i)
        ::aiger_add_constraint(result.get(), model.constraints[i].lit, model.constraints[i].name);
    for (const auto lit : bad_states(model)) ::aiger_add_bad(result.get(), lit, nullptr);
    result->maxvar = std::max(result->maxvar, model.maxvar);
    return result;
}

std::shared_ptr<aiger> strengthen(const aiger& model, const aiger& certificate) {
    auto result = copy(model);
    std::vector<unsigned> latches, inputs, good;
    for (unsigned i = 0; i < model.num_inputs; ++i) inputs.push_back(model.inputs[i].lit);
    for (unsigned i = 0; i < model.num_latches; ++i) latches.push_back(model.latches[i].lit);
    const Builder to{result.get()};
    const auto invariant = to.all(add_invariant(to, model, certificate, latches, inputs));
    for (unsigned i = 0; i < result->num_bad; ++i) good.push_back(result->bad[i].lit ^ 1);
    result->num_bad = 0;
    ::aiger_add_bad(result.get(), to.land(to.all(good), invariant) ^ 1, nullptr);
    return result;
}

bool replay(const aiger& model, Unsafe& run) {
    std::vector<char> value(std::size_t(model.maxvar) + 1);
    const auto of = [&](unsigned lit) { return bool(value[lit >> 1]) != bool(lit & 1); };
    const auto order = gate_order(model);
    const auto bad = bad_states(model);
    auto state = run.state;
    if (state.size() != model.num_latches) return false;
    for (unsigned i = 0; i < model.num_latches; ++i)
        if (const auto reset = model.latches[i].reset; reset <= 1 && state[i] != bool(reset)) return false;
    for (std::size_t t = 0; t < run.inputs.size(); ++t) {
        if (run.inputs[t].size() != model.num_inputs) return false;
        for (unsigned i = 0; i < model.num_latches; ++i) value[model.latches[i].lit >> 1] = state[i];
        for (unsigned i = 0; i < model.num_inputs; ++i) value[model.inputs[i].lit >> 1] = run.inputs[t][i];
        for (const auto i : order) value[model.ands[i].lhs >> 1] = of(model.ands[i].rhs0) && of(model.ands[i].rhs1);
        for (unsigned i = 0; i < model.num_constraints; ++i) if (!of(model.constraints[i].lit)) return false;
        if (std::any_of(bad.begin(), bad.end(), of)) {
            run.inputs.resize(t + 1);
            return true;
        }
        for (unsigned i = 0; i < model.num_latches; ++i) state[i] = of(model.latches[i].next);
    }
    return false;
}

void write_run(const Unsafe& run, const fs::path& path) {
    std::ofstream out(path);
    out.exceptions(std::ios::badbit | std::ios::failbit);
    const auto line = [&](const std::vector<bool>& bits) {
        for (const bool bit : bits) out << (bit ? '1' : '0');
        out << '\n';
    };
    out << "1\nb0\n";
    line(run.state);
    for (const auto& cycle : run.inputs) line(cycle);
    out << ".\n";
}

Unsafe read_run(const fs::path& path) {
    std::ifstream in(path);
    std::string line;
    const auto next = [&] {
        do
            if (!std::getline(in, line)) throw std::runtime_error(path.string() + ": the witness is incomplete");
        while (!line.empty() && (line[0] == 'c' || line[0] == 'u'));
    };
    const auto bits = [&] {
        if (line.find_first_not_of("01x") != line.npos) throw std::runtime_error(path.string() + ": the witness has the line " + line);
        std::vector<bool> result;
        for (const char c : line) result.push_back(c == '1');
        return result;
    };
    next();
    if (line != "1") throw std::runtime_error(path.string() + ": not a witness");
    do next();
    while (!line.empty() && line[0] == 'b');
    Unsafe run{bits(), {}};
    for (next(); line != "."; next()) run.inputs.push_back(bits());
    return run;
}

} // namespace crisp::ic3
