#pragma once
// Exchangeable searches for an invariant or a counterexample of an AIGER circuit. None is trusted: certify.cpp turns their
// answers into certificates, which count only if vmc-check accepts them.

#include "answer.hpp"

#include <filesystem>
#include <memory>
#include <string>
#include <vector>

namespace crisp::ic3 {

class Backend {
public:
    virtual ~Backend() = default;
    // SCRATCH is an empty directory for files. Throws an exception if the search fails.
    virtual Answer search(const aiger& model, const std::filesystem::path& scratch, const Stop&) const = 0;
};

// The IC3 of ic3.hpp, in this process.
std::unique_ptr<Backend> builtin();

// A command of ABC, such as pdr or bmc3.
std::unique_ptr<Backend> abc(std::string program, std::string command);

// Any other program. In its arguments, {model} stands for the AIGER file that it reads and {certificate} for the file that
// it writes: a circuit as in Safe, or an AIGER witness. The file alone counts, not the exit status or the output.
std::unique_ptr<Backend> external(std::vector<std::string> command);

} // namespace crisp::ic3
