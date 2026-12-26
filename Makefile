JOBS ?= 4
CMAKE ?= cmake
SMART := src/components/smartVerilog
SMART_DEPS_ROOT ?= $(SMART)/.deps
SMART_DEPS_INSTALL := src/components/install-smart-deps.sh
CVC5_ROOT ?= src/components/cvc5/packages/1.4.2
VEVAL := src/components/veval
HWCBMC := src/components/hw-cbmc
CBMC := $(HWCBMC)/lib/cbmc
SLANG := src/components/slang
SLANG_PATCHED := build/slang-patched
SLANG_PATCH := src/slang-to-ebmc/slang-v11-plena.patch
SLANG_EBMC := build/slang-to-ebmc
# The fork's makefile for src/ebmc, extended with Crisp's own programs.
EBMC_MAKE = $(MAKE) -s -C $(HWCBMC)/src/ebmc -f Makefile -f "$(abspath src/check/ebmc.mk)" CRISP_ROOT="$(CURDIR)"
# CalVer YY.M.D[.N] for releases (spec 49); source builds report dev.
VERSION ?= dev
CALVER := ^[0-9]{2}\.([1-9]|1[0-2])\.([1-9]|[12][0-9]|3[01])(\.[1-9][0-9]*)?$$
FRONT_OBJECTS := build/front/parse.o build/front/prepare.o
# IC3 for certify on. It needs no code of EBMC, only the AIGER library and the MiniSat that are part of hw-cbmc's tree.
IC3 := $(addprefix build/ic3/,gates.o cone_solver.o circuit.o ic3.o backend.o)
IC3_LIBRARIES := $(addprefix build/ic3/,aiger.o Solver.o Options.o System.o)
IC3_MINISAT := $(HWCBMC)/src/old-ic3/minisat
IC3_INCLUDES := -isystem $(HWCBMC)/3p -isystem $(IC3_MINISAT) -isystem $(CBMC)/src
APP_OBJECTS := build/main.o build/check/run.o build/check/process.o $(FRONT_OBJECTS) $(IC3)

.PHONY: crisp clean ebmc slang-ebmc test test-front test-ic3 test-witness test-slang test-slang-unit test-veval test-smart deps smart smart-deps slang dist FORCE
# The default target: Crisp, EBMC with the Slang front end, and the slang program that rtl-mode strict runs.
crisp: build/crisp build/ebmc-slang slang

$(HWCBMC)/src/ebmc/Makefile:
	git submodule update --init -- $(HWCBMC)

$(CBMC)/src/Makefile: | $(HWCBMC)/src/ebmc/Makefile
	git -C $(HWCBMC) submodule update --init -- lib/cbmc

$(CBMC)/minisat-2.2.1/minisat/core/Solver.h: | $(CBMC)/src/Makefile
	$(MAKE) -C $(CBMC)/src minisat2-download

$(SLANG_PATCHED)/.patched: $(SLANG)/CMakeLists.txt $(SLANG_PATCH)
	@mkdir -p "$(dir $@)"
	rm -rf "$(SLANG_PATCHED)"
	git clone --shared "$(SLANG)" "$(SLANG_PATCHED)"
	git -C "$(SLANG_PATCHED)" checkout --detach "$$(git -C "$(SLANG)" rev-parse HEAD)"
	git -C "$(SLANG_PATCHED)" apply "$(abspath $(SLANG_PATCH))"
	touch "$@"

ebmc: $(HWCBMC)/src/ebmc/Makefile $(CBMC)/src/Makefile $(CBMC)/minisat-2.2.1/minisat/core/Solver.h
	+$(MAKE) -s -C $(HWCBMC)/src -j$(JOBS) ebmc.dir

# The Slang front end, a C++20 library compiled against hw-cbmc's headers with the compiler of the engine.
slang-ebmc: $(SLANG_PATCHED)/.patched $(HWCBMC)/src/ebmc/Makefile $(CBMC)/src/Makefile
	$(CMAKE) -S src/slang-to-ebmc -B $(SLANG_EBMC) -DCMAKE_BUILD_TYPE=Release -DBUILD_SHARED_LIBS=OFF \
		-DCMAKE_CXX_COMPILER="$(lastword $(CXX))" -DSLANG_SOURCE="$(abspath $(SLANG_PATCHED))" \
		-DEBMC_SRC="$(abspath $(HWCBMC)/src)"
	$(CMAKE) --build $(SLANG_EBMC) --target slang-ebmc --parallel "$(JOBS)"

build/crisp: $(APP_OBJECTS) ebmc slang-ebmc
	+$(EBMC_MAKE) CRISP_OBJECTS="$(abspath $(APP_OBJECTS))" "$(abspath $@)"

# After build/crisp: two runs of the fork's makefile at once would race.
build/ebmc-slang: build/crisp
	+$(EBMC_MAKE) "$(abspath $@)"

# The version and the Crisp, EBMC, MALT and slang commits; replaced only when they change.
build/version.h: FORCE
	@mkdir -p $(@D); c=$$(git rev-parse --short=12 HEAD 2>/dev/null || echo unknown); \
	git diff --quiet --ignore-submodules=dirty HEAD -- 2>/dev/null || c=$$c-dirty; \
	pin() { git rev-parse --short=12 HEAD:$$1 2>/dev/null || echo unknown; }; \
	printf '#define CRISP_VERSION "%s"\n#define CRISP_COMMIT "%s"\n#define CRISP_PINS "EBMC %s\\nMALT %s\\nslang %s\\n"\n' \
		'$(VERSION)' "$$c" "$$(pin $(HWCBMC))" "$$(pin $(SMART))" "$$(pin $(SLANG))" > $@.new; \
	if cmp -s $@.new $@; then rm -f $@.new; else mv $@.new $@; fi
FORCE:

# Crisp's own outputs only; submodule builds and the release inputs in build/ stay.
clean:
	rm -rf build/crisp build/ebmc-slang $(SLANG_EBMC) build/main.o build/main.d build/version.h build/version.h.new \
		build/check build/front build/ic3 build/veval build/tests build/dist build/malt dist/bin/malt dist/bin/vmc-check

build/main.o build/check/run.o: build/version.h
build/main.o build/check/run.o: CPPFLAGS += -Ibuild
build/%.o: src/%.cpp Makefile
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -Wall -Wextra -Wpedantic -MMD -MP -Isrc -c $< -o $@

$(IC3): | $(CBMC)/src/Makefile
$(IC3) build/ic3/main.o: CPPFLAGS += $(IC3_INCLUDES) -O2
build/ic3/aiger.o: $(HWCBMC)/3p/aiger-1.9/aiger.c | $(CBMC)/src/Makefile
	@mkdir -p $(@D)
	$(CC) -O2 $(CFLAGS) -c $< -o $@
# With the flags of hw-cbmc's own build. The program and the tests link this copy, Crisp has the one in EBMC.
IC3_MINISAT_FLAGS := $(IC3_INCLUDES) -std=c++17 -O3 -DNDEBUG -D__STDC_LIMIT_MACROS -D__STDC_FORMAT_MACROS -w
build/ic3/%.o: $(IC3_MINISAT)/minisat/core/%.cc | $(CBMC)/src/Makefile
	@mkdir -p $(@D)
	$(CXX) $(IC3_MINISAT_FLAGS) $(CXXFLAGS) -c $< -o $@
build/ic3/%.o: $(IC3_MINISAT)/minisat/utils/%.cc | $(CBMC)/src/Makefile
	@mkdir -p $(@D)
	$(CXX) $(IC3_MINISAT_FLAGS) $(CXXFLAGS) -c $< -o $@

# IC3 as a program of its own: an external backend for certify on, and for benchmarks.
build/tests/crisp-ic3: build/ic3/main.o $(IC3) build/check/process.o $(IC3_LIBRARIES)
	@mkdir -p $(@D)
	$(CXX) $(LDFLAGS) -o $@ $^ $(LDLIBS) -pthread

# The tests of src/ic3 and src/check/lrat.cpp, with the sanitizers in all of the code that they run, also in the
# libraries. Clang is for a GCC without their runtime. The AIGER library fails two of the checks: it copies 0 bytes from a
# null pointer, and calls getc through a pointer of another type.
SANITIZE_CXX ?= $(if $(filter /%,$(shell $(CXX) -print-file-name=libasan.so)),$(CXX),clang++)
IC3_SANITIZE := -g -O1 -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all
build/tests/test-ic3: tests/ic3/test.cpp $(IC3:build/%.o=src/%.cpp) src/check/process.cpp src/check/lrat.cpp src/check/lrat.hpp $(wildcard src/ic3/*.hpp) Makefile | $(CBMC)/src/Makefile
	@mkdir -p $(@D)
	$(SANITIZE_CXX) $(IC3_SANITIZE) -fno-sanitize=nonnull-attribute,function -w -x c -c $(HWCBMC)/3p/aiger-1.9/aiger.c -o $@.o
	$(SANITIZE_CXX) $(IC3_MINISAT_FLAGS) $(IC3_SANITIZE) -Isrc -o $@ $(filter %.cpp,$^) $(IC3_MINISAT)/minisat/core/Solver.cc \
		$(IC3_MINISAT)/minisat/utils/Options.cc $(IC3_MINISAT)/minisat/utils/System.cc $@.o $(LDFLAGS) $(LDLIBS) -pthread

build/tests/front.o: tests/front/interface.cpp Makefile
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 -Wall -Wextra -Wpedantic -MMD -MP -Isrc -c $< -o $@

build/tests/test-front: build/tests/front.o $(FRONT_OBJECTS)
	$(CXX) $(LDFLAGS) -o $@ $^ $(LDLIBS)

test-front: build/crisp slang build/tests/test-front
	bash tests/front/run.sh

test-ic3: build/tests/test-ic3
	build/tests/test-ic3

test-witness: build/crisp
	+$(EBMC_MAKE) "$(abspath build/tests/test-witness)"
	build/tests/test-witness

# The Slang front end's own suite, run through EBMC's command line, and its unit tests.
test-slang: build/ebmc-slang
	cd tests/slang && "$(abspath $(CBMC))/regression/test.pl" -e -p -c "$(abspath $<)" && \
		python3 frontend/worker.py "$(abspath $<)" && python3 m2-timing/slot-trace.py "$(abspath $<)"

test-slang-unit: build/ebmc-slang
	+$(EBMC_MAKE) "$(abspath build/tests/test-slang-unit)"
	build/tests/test-slang-unit

# veval's own tests: 16 CTests on programs built from the objects of build/crisp.
test-veval: build/ebmc-slang
	+$(EBMC_MAKE) test-veval
	$(CMAKE) -S "$(VEVAL)/test" -B build/tests/veval -DBIN="$(abspath build/tests)" -DEBMC="$(abspath $<)"
	TMPDIR="$(abspath build/tests/veval)" ctest --test-dir build/tests/veval --output-on-failure -j "$(JOBS)"

test: test-front test-ic3 test-witness
	bash tests/cases/run.sh

$(SLANG)/CMakeLists.txt:
	git submodule update --init -- $(SLANG)

# rtl-mode strict runs slang's command-line program, built from the v11.0 tag into $(SLANG)/build (spec 23).
slang: $(SLANG)/CMakeLists.txt
	$(CMAKE) -S "$(SLANG)" -B "$(SLANG)/build" -DCMAKE_BUILD_TYPE=Release -DSLANG_INCLUDE_TOOLS=ON \
		-DSLANG_INCLUDE_TESTS=OFF -DSLANG_INCLUDE_INSTALL=OFF -DSLANG_INCLUDE_PYLIB=OFF -DSLANG_INCLUDE_DOCS=OFF
	$(CMAKE) --build "$(SLANG)/build" --target slang_driver --parallel "$(JOBS)"

# Distribution tools. Core C++ builds do not need Cargo or Lake.
MALT_RUST_DIR ?= $(SMART)/rust
SLANG_ROOT ?= $(SLANG)
SLANG_BUILD_DIR ?= $(SLANG_ROOT)/build
CADICAL_TAG := rel-2.1.3-elevate
CADICAL_SRC := build/cadical-$(CADICAL_TAG)
CADICAL_LIB_DIR ?= $(CADICAL_SRC)/build
VMC_CHECK_DIR ?= src/components/vmc-check
.PHONY: malt vmc-check

# Pin CaDiCaL rel-2.1.3-elevate for deterministic release builds.
$(CADICAL_SRC)/build/makefile:
	@mkdir -p build
	curl -fsSL "https://github.com/arminbiere/cadical/archive/$(CADICAL_TAG).tar.gz" -o $(CADICAL_SRC).tar.gz
	echo "15e1e82f7f9a9da0e97070cb8ac41d5b32139f65d54f72d2ff84849b0466ef92  $(CADICAL_SRC).tar.gz" | sha256sum -c -
	tar -C build -xzf $(CADICAL_SRC).tar.gz
	cd $(CADICAL_SRC) && ./configure CXX="$(CXX)" -fPIC

$(CADICAL_SRC)/build/libcadical.a: $(CADICAL_SRC)/build/makefile
	$(MAKE) -C $(@D) -j$(JOBS) libcadical.a

ifeq ($(MALT_RUST_DIR),$(SMART)/rust)
malt: $(SMART)/CMakeLists.txt
endif
ifeq ($(SLANG_BUILD_DIR),$(SLANG)/build)
malt: slang
endif
malt: $(CADICAL_LIB_DIR)/libcadical.a
	cd "$(MALT_RUST_DIR)" && CXX="$(CXX)" SLANG_ROOT="$(abspath $(SLANG_ROOT))" \
		SLANG_BUILD_DIR="$(abspath $(SLANG_BUILD_DIR))" CADICAL_LIB_DIR="$(abspath $(CADICAL_LIB_DIR))" \
		cargo build --release --locked --bin malt --jobs "$(JOBS)" --target-dir "$(abspath build/malt)"
	install -Dm755 build/malt/release/malt dist/bin/malt

src/components/vmc-check/lakefile.toml:
	git submodule update --init -- src/components/vmc-check

ifeq ($(VMC_CHECK_BIN),)
vmc-check: $(VMC_CHECK_DIR)/lakefile.toml
	cd "$(VMC_CHECK_DIR)" && lake build vmc-check
	install -Dm755 "$(VMC_CHECK_DIR)/.lake/build/bin/vmc-check" dist/bin/vmc-check
else
vmc-check:
	install -Dm755 "$(VMC_CHECK_BIN)" dist/bin/vmc-check
endif

# The release archive (spec 49). release/build.sh builds the solvers in the release container.
BUNDLE_SMART ?= off
BUNDLE_SOLVERS ?= on
SOLVERS := $(if $(filter on,$(BUNDLE_SOLVERS)),build/solvers/bin/yices-smt2 build/solvers/bin/ltl2tgba)
DIST := build/dist/crisp-$(VERSION)-linux-x86_64
EXAMPLES := $(addprefix tests/cases/,level-word.salt counter.sv ram-word.sv factor.sv \
	buechi.salt buechi.sv rtl-mode.salt rtl-legal.sv rtl-before.sv rtl-enum.sv rtl-initial.sv rtl-fatal.sv)
ifneq ($(filter dist,$(MAKECMDGOALS)),)
ifeq ($(shell echo '$(VERSION)' | grep -Eq '$(CALVER)' && echo ok),)
$(error make dist: VERSION '$(VERSION)' is not CalVer YY.M.D[.N])
endif
endif
dist: crisp malt vmc-check $(if $(filter on,$(BUNDLE_SMART)),smart)
	@for f in $(SOLVERS); do test -x $$f || { echo "make dist: $$f is missing; see release/build.sh" >&2; exit 2; }; done
	rm -rf $(DIST)
	mkdir -p $(DIST)/bin $(DIST)/share/crisp/examples
	install -m755 build/crisp $(SLANG)/build/bin/slang dist/bin/malt dist/bin/vmc-check $(SOLVERS) $(DIST)/bin/
ifeq ($(BUNDLE_SMART),on)
	install -m755 $(SMART)/build/smart $(DIST)/bin/
endif
	install -m755 build/ebmc-slang $(DIST)/bin/ebmc
	ln -s ebmc $(DIST)/bin/ebmc-slang
	cp -r examples/token $(DIST)/share/crisp/examples/
	cp $(EXAMPLES) $(DIST)/share/crisp/examples/
	cp -r LICENSE THIRD_PARTY_NOTICES.md licenses release/README-binary.md $(DIST)/
	tar -C $(dir $(DIST)) -czf $(DIST).tar.gz $(notdir $(DIST))
	cd $(dir $(DIST)) && sha256sum $(notdir $(DIST)).tar.gz > SHA256SUMS

-include $(APP_OBJECTS:.o=.d) build/tests/front.d build/ic3/main.d

$(SMART)/CMakeLists.txt:
	git submodule update --init -- $(SMART)

deps: ebmc smart-deps
	SMART_DEPS_ROOT="$(abspath $(SMART_DEPS_ROOT))" CVC5_ROOT="$(abspath $(CVC5_ROOT))" "$(SMART_DEPS_INSTALL)" --deps-only

smart-deps: $(SMART)/CMakeLists.txt
	@if test -L "$(SMART_DEPS_ROOT)"; then unlink "$(SMART_DEPS_ROOT)"; fi
	SMART_DEPS_ROOT="$(abspath $(SMART_DEPS_ROOT))" CVC5_ROOT="$(abspath $(CVC5_ROOT))" "$(SMART_DEPS_INSTALL)" --build-deps

.PHONY: $(SMART)/build
$(SMART)/build: | $(SMART)/CMakeLists.txt
$(SMART)/build:
	@if test -L "$@"; then unlink "$@"; fi; mkdir -p "$@"

smart: ebmc slang smart-deps | $(SMART)/build
	$(CMAKE) -S "$(SMART)" -B "$(SMART)/build" -DCMAKE_BUILD_TYPE=Release \
		-DSMART_EXTERNAL_HWCBMC=ON -DSMART_HWCBMC_DIR="$(abspath $(HWCBMC))" \
		-DSLANG_ROOT="$(abspath $(SLANG))" -DSLANG_BUILD_DIR="$(abspath $(SLANG)/build)" \
		-DSMART_DEPS_ROOT="$(abspath $(SMART_DEPS_ROOT))" -DCVC5_ROOT="$(abspath $(CVC5_ROOT))"
	$(CMAKE) --build "$(SMART)/build" --target smart --parallel "$(JOBS)"

test-smart: smart crisp
	$(CMAKE) --build "$(SMART)/build" --target test_smart_ebmc --parallel "$(JOBS)"
	bash tests/smart/run.sh
