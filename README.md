# crisp

Crisp is formal verification for the LLM era. It aims to be:

- **Cheap.** Low cost in CPU, memory and setup.
- **Real proofs.** Sound, unbounded proofs. A bounded check is never passed off as a proof.
- **Fast failure feedback.** When a design, property or lemma is wrong, Crisp fails quickly with a
  counterexample or a clear diagnostic.

## Quick start

From a release: download the archive for your version (for example `crisp-26.12.6-linux-x86_64.tar.gz`) from the [Releases page](https://github.com/Chip-shop/crisp/releases):

```sh
tar -xzf crisp-26.12.6-linux-x86_64.tar.gz
cd crisp-26.12.6-linux-x86_64
export PATH="$PWD/bin:$PATH"
crisp share/crisp/examples/token/token.salt prove
```

The solvers Crisp needs are bundled in `bin/`. SMART also needs Verilator on your `PATH`.

From source (a C++20 toolchain, Flex, Bison, CMake and Python 3; the build fetches the rest):

```sh
git clone --recursive https://github.com/Chip-shop/crisp.git
cd crisp
make
./build/crisp examples/token/token.salt prove
```

## How it works

You describe a check in a `.salt` task file: the design files, the top module, the clock and reset, and
one or more tasks, each with a mode such as `bmc`, `kind`, `pdr` or `compose`. Crisp runs the tasks and exits with:

- **0** when every property holds. A `mode bmc` task also exits 0 when every property passed up to its
  bound; Crisp reports that as `passed`, never as `proved`.
- **1** when a property is refuted, with a counterexample.
- **2** on an input or engine error.
- **3** when the result is incomplete or unknown, for example a timeout or a task with no assertions.

Beyond the basic engines:

- `mode compose` builds a proof from cut obligations, each proved on its own.
- `smart on` mines extra assertions with SMART ([Chip-shop/malt](https://github.com/Chip-shop/malt)).
- `veval on` splits the check hierarchically with veval ([Chip-shop/slice](https://github.com/Chip-shop/slice)).

Everything else (task-file details, `rtl-mode`, the goto-vv frontend, optional components and their tests,
lasso certificates, environment variables) is in [docs/usage.md](docs/usage.md).
