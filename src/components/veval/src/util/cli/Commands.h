// Entry points that main() dispatches to.
#pragma once
#include <util/irep.h>

namespace veval::cli {
struct CommandLineOptions;
int runContracts(const CommandLineOptions&);
int runConnections(const CommandLineOptions&);
int runInspectSva(const CommandLineOptions&);
int runReachability(const CommandLineOptions&);
int runUndrivenSignals(const CommandLineOptions&);
int runLowering(const CommandLineOptions&);
} // namespace veval::cli

namespace veval::workflow {
int main(int argc, char **argv);
int prepareSources(int argc, char **argv);
int executeOwned(int argc, char **argv);
int superviseCommand(int argc, char **argv);
bool containsFormalStatement(const irept &);
} // namespace veval::workflow
