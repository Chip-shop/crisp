#ifndef EBMC_SLANG_OPTIONS_H
#define EBMC_SLANG_OPTIONS_H

#include <string>

class cmdlinet;

/// The clock mode that the options request: "auto", "single" or "multi".
/// Resolves the legacy switch --slang-multi-clock.
std::string slang_clock_mode(const cmdlinet &);

/// Is an option given that a native retry cannot honor?
bool slang_requires_lowering(const cmdlinet &);

/// The reset expression of the model: the value of --reset or, without that
/// option, what slang_initial_reset() announced. Empty if there is none.
std::string slang_reset(const cmdlinet &);

#endif
