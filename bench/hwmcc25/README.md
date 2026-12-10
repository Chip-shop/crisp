# HWMCC'25 evaluation harness

This script measures the HWMCC'25 safety, bit-vector, and array tracks. Each row is one engine configuration on one file.

| Config | Engine |
|---|---|
| C1 | Crisp `mode pdr`, bit level |
| C2 | Crisp `mode kind`, doubling depth, AIGER `auto` / BTOR2 `word` |
| C3 | Crisp `mode bmc`, doubling depth, AIGER `bit` / BTOR2 `word`, refutations only |
| R1 | ABC `pdr` on AIGER after folding constraints with `aigunconstraint` and handling free latch initialization with `undc` |
| R2i / R2k | Pono `ic3bits` / `ind` on BTOR2 |
| R3 | `btormc --kind` on BTOR2 |
| R4 | Optional nuXmv `check_invar_ic3` on AIGER, installed separately under its own license |

Crisp takes an explicit depth for each k-induction invocation. Pono's `ic3bits` in the tested suite reports unsupported array cases as unknown. R4 is optional and was unavailable in the gulpin smoke.

Keep a harness checkout and a separate worktree for the pinned Crisp build. Build with GCC 14.2.1 or another C++20 toolchain, GNU Make, CMake, Flex, Bison, Python 3, and the [source prerequisites](../../README.md).

```sh
HARNESS="$PWD/crisp-harness"
BUILD="$PWD/crisp-build"
git clone https://github.com/Chip-shop/crisp.git "$HARNESS"
git -C "$HARNESS" worktree add --detach "$BUILD" d477e59324e4c04a3bd1cb34fde06ce567416291
git -C "$BUILD" submodule update --init --recursive
make -C "$BUILD" JOBS=4
"$BUILD/build/crisp" --version
```

Use Python 3.8+, `systemd-run --user`, Spot `ltl2tgba` and Yices `yices-smt2` on `PATH`. The tested reference suite is OSS CAD Suite `2026-04-09` (ABC 1.01, Boolector `btormc` 3.2.4, Yices 2.7.0, and the Pono, AIGER, and BTOR2 tools from that build). Pass its `bin/` with `--bin`. The historical 30-file smoke uses Crisp `061421d7` with recorded 5 and 32 GiB limits. The PR gate checks the newer build and the explicit SALT memory limit.

Download HWMCC'25 v1 from [Zenodo record 17428464](https://zenodo.org/records/17428464) into one directory. Use the `SHA256SUMS` file beside this README as the download list and verify each archive and CSV before extracting.

```bash
H=/absolute/path/to/hwmcc25
SUMS="$HARNESS/bench/hwmcc25/SHA256SUMS"
mkdir -p "$H"
(
  cd "$H"
  while read -r hash name; do
    curl -fL --output "$name" "https://zenodo.org/records/17428464/files/$name?download=1"
  done < "$SUMS"
  sha256sum -c "$SUMS"
  for archive in hwmcc25-benchmarks-*.tar.gz; do tar -xzf "$archive"; done
)
```

On gala, use at most four jobs, with one or two threads per job and 120 GiB per job. Run from the harness checkout after building the pinned Crisp binary above. Keep pass output directories separate.

```bash
set -euo pipefail
C="$BUILD/build/crisp"
T=/path/to/oss-cad-suite/bin
export PATH="$T:$PATH"   # also include Spot's bin directory
ulimit -c 0
JOBS=$(awk '/^MemAvailable:/ {n=int($2/125829120); print (n<4?n:4)}' /proc/meminfo)
[ "$JOBS" -ge 1 ] || { echo 'Less than 120 GiB available' >&2; exit 1; }
RUN=(python3 "$HARNESS/bench/hwmcc25/hwmcc25.py")
COMMON=(--dataset "$H" --published "$H" --crisp "$C" --bin "$T"
        --jobs "$JOBS" --mem 120 --ram 116 --threads 1)
# With a user-installed nuXmv, uncomment this before both passes:
# COMMON+=(--configs C1,C2,C3,R1,R2i,R2k,R3,R4 --nuxmv /path/to/nuXmv)
"${RUN[@]}" run "${COMMON[@]}" --out passA --timeout 300
"${RUN[@]}" report --out passA --published "$H" --timeout 300
"${RUN[@]}" run "${COMMON[@]}" --out passB --timeout 3600 --only-unsolved passA
"${RUN[@]}" report --out passB --published "$H" --timeout 3600
```

Pass B checks the pass A results before selecting files with no decisive answer. For the local smoke, pass `--files "$HARNESS/bench/hwmcc25/smoke-files.tsv" --mem 32 --ram 28 --jobs 1` under the shared build lock. Keep both memory limits and the solver settings fixed across sides of a parity comparison. Run errors and OOMs are recorded as unknown. A published-answer contradiction or failed witness replay stops further admissions and causes a nonzero exit.

`report` writes `results.tsv` and `report.md` with per-row memory limits, solved counts, PAR-2, and a gap list. Original-format witnesses are replayed with `aigsim -c` or `btorsim -c`. Crisp's VCDs, ABC witnesses from the transformed model, and answers with no original-format witness are counted separately as uncertified. If the simulator crashes, the answer stays uncertified and the row records the crash. A partial or rejected witness is a failed replay. Run `controls --out DIR --published "$H"` under a memory cap to check flipped verdicts and require at least one truncated witness to be rejected. Some truncated witnesses can still reach a bad state and do not count as negative controls.
