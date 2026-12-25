#pragma once
// AIGER circuits: files, construction, simulation, and certificates about them.

#include "answer.hpp"

#include <filesystem>
#include <memory>
#include <string>
#include <vector>

extern "C" {
#include <aiger-1.9/aiger.h>
}

namespace crisp::ic3 {

std::shared_ptr<aiger> new_circuit();
// Both throw std::runtime_error with the name of the file.
std::shared_ptr<aiger> read_circuit(const std::filesystem::path&);
void write_circuit(aiger&, const std::filesystem::path&); // in ASCII if the name ends in .aag

// The bad states. A file without any AIGER 1.9 section has them as its outputs.
std::vector<unsigned> bad_states(const aiger&);

// Adds gates to a circuit under construction.
struct Builder {
    aiger* aig;
    unsigned fresh() const { return 2 * (aig->maxvar + 1); }
    unsigned input() const {
        const auto lit = fresh();
        ::aiger_add_input(aig, lit, nullptr);
        return lit;
    }
    unsigned land(unsigned a, unsigned b) const {
        if (a == 0 || b == 0) return 0;
        if (a == 1 || b == 1) return a == 1 ? b : a;
        const auto lit = fresh();
        ::aiger_add_and(aig, lit, a, b);
        return lit;
    }
    unsigned lor(unsigned a, unsigned b) const { return land(a ^ 1, b ^ 1) ^ 1; }
    unsigned all(const std::vector<unsigned>& lits) const {
        unsigned result = 1;
        for (const auto lit : lits) result = land(result, lit);
        return result;
    }
    // Copy the gates of `from'. `value' has a literal for each of its variables: given for the inputs and latches, and
    // filled in for the gates.
    void copy(const aiger& from, std::vector<unsigned>& value) const;
};

// The gates of a circuit, by index, each after those it depends on. Throws if there is a cycle.
std::vector<unsigned> gate_order(const aiger&);

// The conjuncts of a certificate about MODEL (see Safe) in the circuit of `to', whose literals for the model's latches and
// inputs are given. Gates that `to' has are used again. In a certificate that is a copy of the model, a latch or input has
// the symbol `= LITERAL', as in Certifaiger's format, or else its position in the model. Throws if it does not fit.
std::vector<unsigned> add_invariant(const Builder& to, const aiger& model, const aiger& certificate,
                                    const std::vector<unsigned>& latches, const std::vector<unsigned>& inputs);

// Whether a certificate is an invariant of the latches rather than a copy of the model.
bool is_invariant(const aiger& certificate);

std::shared_ptr<aiger> copy(const aiger&);

// A copy of MODEL whose only bad state is one of MODEL or a violation of the certificate's invariant.
std::shared_ptr<aiger> strengthen(const aiger& model, const aiger& certificate);

// End a run at its first bad state. Returns false if it has none, or if it is not a run of the model.
bool replay(const aiger& model, Unsafe&);

// An AIGER witness file. Reading throws std::runtime_error.
void write_run(const Unsafe&, const std::filesystem::path&);
Unsafe read_run(const std::filesystem::path&);

} // namespace crisp::ic3
