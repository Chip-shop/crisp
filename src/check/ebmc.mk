# Loaded after the fork's src/ebmc/Makefile, so the adapter has precisely
# the same CP_* flags, irep vocabulary and solver libraries as the engine.
# -MMD writes this tree's absolute paths into the .d files; rewrite them to
# $(CRISP_ROOT), so a copied tree depends on its own sources and headers.
CRISP_DEPS = sed -i 's|$(CRISP_ROOT)/|$$(CRISP_ROOT)/|g' $(@:.o=.d)

# The Slang front end (src/slang-to-ebmc) and its libraries, built by CMake. src/ comes
# first in the include path, so that its headers win over those of an older hw-cbmc.
CRISP_SLANG := $(shell cat "$(CRISP_ROOT)/build/slang-to-ebmc/slang-ebmc.libs")
LIBS += -pthread

CRISP_ADAPTER := $(addprefix $(CRISP_ROOT)/build/check/,engine.o vacuity.o bounded.o witness.o certify.o equal_nets.o lrat.o)
$(CRISP_ADAPTER): $(CRISP_ROOT)/build/check/%.o: $(CRISP_ROOT)/src/check/%.cpp $(CRISP_ROOT)/src/check/ebmc.mk
	@mkdir -p "$(@D)"
	$(CXX) -I"$(CRISP_ROOT)/src" $(CP_CXXFLAGS) -c $< -o $@
	$(CRISP_DEPS)

# equal_nets.cpp runs the search of CBMC's MiniSat itself.
$(CRISP_ROOT)/build/check/equal_nets.o: CP_CXXFLAGS += -isystem $(CPROVER_DIR)/../minisat-2.2.1

-include $(CRISP_ADAPTER:.o=.d)

# veval's lowering steps (spec 25), with the engine's flags and veval's headers.
CRISP_LOWER := $(CRISP_ROOT)/build/check/lower.o
$(CRISP_LOWER): $(CRISP_ROOT)/src/check/lower.cpp $(CRISP_ROOT)/src/check/ebmc.mk
	@mkdir -p "$(@D)"
	$(CXX) $(filter-out -Werror,$(CP_CXXFLAGS)) -I"$(CRISP_ROOT)/src" -I"$(CRISP_ROOT)/src/components/veval/src" -c $< -o $@
	$(CRISP_DEPS)

-include $(CRISP_LOWER:.o=.d)

# veval's lowering (spec 25), compiled with the engine's flags and linked
# against the engine's hw-cbmc libraries. veval's code is not -Werror clean
# under the engine's warning flags, so warnings stay warnings here.
CRISP_VEVAL := $(CRISP_ROOT)/src/components/veval/src
CRISP_VEVAL_SOURCES := \
	frontend/rtl/ElaboratedDesign.cpp frontend/rtl/PortEquations.cpp \
	frontend/sva/ClockSampling.cpp frontend/sva/LocalVariables.cpp \
	frontend/sva/Properties.cpp frontend/sva/SourceProperties.cpp \
	lowering/LowerDesign.cpp \
	lowering/Symbolic/BitRewriting.cpp lowering/Symbolic/CombinationalDefinitions.cpp \
	lowering/Symbolic/PropertySubstitution.cpp lowering/Symbolic/SignalAliases.cpp \
	lowering/connectivity/ConnectionMap.cpp lowering/connectivity/OutsideDrivers.cpp \
	lowering/environment/LocalEnvironment.cpp \
	lowering/output/PrintLanding.cpp lowering/output/WriteLocalSpecs.cpp \
	lowering/propagation/PropertyLowering.cpp \
	util/verilog/ExpressionPrinter.cpp util/verilog/ProductExpression.cpp
CRISP_VEVAL_OBJECTS := $(patsubst %.cpp,$(CRISP_ROOT)/build/veval/%.o,$(CRISP_VEVAL_SOURCES))
$(CRISP_ROOT)/build/veval/%.o: $(CRISP_VEVAL)/%.cpp $(CRISP_ROOT)/src/check/ebmc.mk
	@mkdir -p "$(@D)"
	$(CXX) $(filter-out -Werror,$(CP_CXXFLAGS)) -I"$(CRISP_ROOT)/src" -I"$(CRISP_VEVAL)" -c $< -o $@
	$(CRISP_DEPS)

-include $(CRISP_VEVAL_OBJECTS:.o=.d)

$(CRISP_ROOT)/build/crisp: $(CRISP_OBJECTS) $(CRISP_ADAPTER) $(CRISP_LOWER) $(CRISP_VEVAL_OBJECTS) $(filter-out main.o,$(OBJ)) $(CRISP_SLANG)
	@set -e; staging=$$(mktemp -d "$(@D)/.link.XXXXXX"); \
	trap 'rm -rf -- "$$staging"' EXIT; \
	$(subst $@,"$$staging/crisp",$(LINKBIN)); mv -- "$$staging/crisp" "$@"

# EBMC's command line with the Slang front end.
CRISP_EBMC_SLANG := $(CRISP_ROOT)/build/slang-to-ebmc/main.o
$(CRISP_EBMC_SLANG): $(CRISP_ROOT)/src/slang-to-ebmc/main.cpp $(CRISP_ROOT)/src/check/ebmc.mk
	$(CXX) $(CP_CXXFLAGS) -c $< -o $@
	$(CRISP_DEPS)

-include $(CRISP_EBMC_SLANG:.o=.d)

$(CRISP_ROOT)/build/ebmc-slang: $(CRISP_EBMC_SLANG) $(filter-out main.o,$(OBJ)) $(CRISP_SLANG)
	$(LINKBIN)

CRISP_WITNESS_TEST := $(CRISP_ROOT)/build/tests/witness.o
$(CRISP_WITNESS_TEST): $(CRISP_ROOT)/tests/cases/witness.cpp $(CRISP_ROOT)/src/check/ebmc.mk
	@mkdir -p "$(@D)"
	$(CXX) $(CP_CXXFLAGS) -I"$(CRISP_ROOT)/src" -c $< -o $@
	$(CRISP_DEPS)

-include $(CRISP_WITNESS_TEST:.o=.d)

$(CRISP_ROOT)/build/tests/test-witness: $(CRISP_WITNESS_TEST) $(filter-out main.o,$(OBJ))
	$(LINKBIN)

# The unit tests of the Slang front end, with EBMC's test driver.
CRISP_SLANG_UNIT := $(CRISP_ROOT)/build/tests/slang_hierarchy.o
$(CRISP_SLANG_UNIT): $(CRISP_ROOT)/tests/unit/slang_hierarchy.cpp $(CRISP_ROOT)/src/check/ebmc.mk
	@mkdir -p "$(@D)"
	$(CXX) -I"$(CRISP_ROOT)/src" $(CP_CXXFLAGS) -I$(CPROVER_DIR)/../unit -c $< -o $@
	$(CRISP_DEPS)

-include $(CRISP_SLANG_UNIT:.o=.d)

$(CRISP_ROOT)/build/tests/unit_tests.o: ../../unit/unit_tests.cpp
	@mkdir -p "$(@D)"
	$(CXX) $(CP_CXXFLAGS) -I$(CPROVER_DIR)/../unit -c $< -o $@

$(CRISP_ROOT)/build/tests/test-slang-unit: $(CRISP_SLANG_UNIT) $(CRISP_ROOT)/build/tests/unit_tests.o $(filter-out main.o,$(OBJ)) $(CRISP_SLANG)
	$(LINKBIN)

# veval's test programs, one for each source in its test directory.
CRISP_VEVAL_TESTS := $(patsubst %,$(CRISP_ROOT)/build/tests/veval-%,NestedArrayWrites MixedArrayDrivers DualPortRam Lower)
$(CRISP_VEVAL_TESTS:=.o): $(CRISP_ROOT)/build/tests/veval-%.o: $(CRISP_VEVAL)/../test/%.cpp $(CRISP_ROOT)/src/check/ebmc.mk
	@mkdir -p "$(@D)"
	$(CXX) $(filter-out -Werror,$(CP_CXXFLAGS)) -I"$(CRISP_ROOT)/src" -I"$(CRISP_VEVAL)" -c $< -o $@
	$(CRISP_DEPS)

-include $(CRISP_VEVAL_TESTS:=.d)

$(CRISP_VEVAL_TESTS): %: %.o $(CRISP_VEVAL_OBJECTS) $(filter-out main.o,$(OBJ)) $(CRISP_SLANG)
	$(LINKBIN)

test-veval: $(CRISP_VEVAL_TESTS)
.PHONY: test-veval
