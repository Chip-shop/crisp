# Crisp for Linux x86_64

Crisp checks SystemVerilog assertions with the EBMC engine. This archive needs glibc 2.28 or later.

```sh
export PATH="$PWD/bin:$PATH"
crisp --version
crisp share/crisp/examples/token/token.salt prove
```

The proof exits with status 0 and reports `token_formal.p_no_conflict` as `proved`. More examples are in
`share/crisp/examples`; the full documentation is in the Crisp repository's `README.md` and `docs/usage.md`.

`bin/` holds `crisp`, `ebmc`, `slang`, `goto-vv`, `smart`, and the solvers `yices-smt2` (Yices 2, for
`level word`) and `ltl2tgba` (Spot, for veval, `mode kind`/`pdr` and temporal assumptions). If your archive
was built without them (`BUNDLE_SOLVERS=off`), install Yices 2 and Spot and put `yices-smt2` and `ltl2tgba`
on `PATH`.

SMART (`smart on` in a `.salt` file) also needs Verilator 5.037 or 5.047, a C++ compiler, make and Python 3,
from apt, Homebrew or oss-cad-suite. `smart --check-env` reports what is missing.

Licenses: `LICENSE` (Crisp), `THIRD_PARTY_NOTICES.md` and `licenses/`.
