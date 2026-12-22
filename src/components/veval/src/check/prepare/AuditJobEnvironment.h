#pragma once
#include "../../util/task/CommandArgumentsAndFiles.h"
#include "util/database/LoweringDatabase.h"
namespace veval::verification {
// Runs after product creation, when the design-only file list is known.
// Publishes advisory metadata; never changes products, Jobs, or verdicts.
void annotateEnvironment(const fs::path &log, const J &jobs,
                         const J &inputs, const J &includes,
                         const J &defines, bool systemVerilog, bool inheritProcessSession);
// A private input view for the advisory audit. Proof inputs are never edited.
// Return the original inputs when their hierarchy cannot be sliced exactly.
J projectEnvironmentInputs(Database &db, const std::string &root,
                           const J &queries, const J &inputs, const fs::path &dir);
}
