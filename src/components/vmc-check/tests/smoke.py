#!/usr/bin/env python3
"""Self-contained smoke test for vmc-check (no external solvers required)."""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VMC = ROOT / ".lake/build/bin/vmc-check"


def run_vmc(*args, env=None):
    return subprocess.run(
        [str(VMC), *map(str, args)],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        env={**os.environ, **(env or {})},
    )


def expect(rc, proc, label):
    if proc.returncode != rc:
        raise AssertionError(
            f"{label}: expected exit {rc}, got {proc.returncode}\n{proc.stdout}"
        )
    print(f"PASS {label} (exit {rc})")


def chain_aig(gates: int) -> bytes:
    """Binary AIGER: one input, one latch q (reset 0), and a chain of gates g1 = q & i,
    g(k+1) = gk & i; the last gate is the next state of q and the bad literal."""
    def varint(n):
        out = bytearray()
        while n >= 128:
            out.append(128 + n % 128)
            n //= 128
        out.append(n)
        return bytes(out)

    last = 2 * (gates + 2)
    out = bytearray(f"aig {gates + 2} 1 1 0 {gates} 1\n{last}\n{last}\n".encode())
    for var in range(3, gates + 3):
        out += varint(2) + varint(2 * var - 4)
    return bytes(out)


def solve_lrat(cnf_path: Path) -> str:
    """Minimal exact DPLL/RUP LRAT prover for tiny test CNFs (no external solver)."""
    clauses = []
    max_var = 0
    for line in cnf_path.read_text().splitlines():
        line = line.strip()
        if not line or line.startswith(("c", "p")):
            continue
        lits = [int(x) for x in line.split() if x != "0"]
        for lit in lits:
            max_var = max(max_var, abs(lit))
        clauses.append(lits)

    proof = []
    next_id = len(clauses) + 1

    def up(extra_units):
        """Unit-propagate clauses + extra_units; return (conflict_hints, assigned) or (None, assigned)."""
        units = dict(extra_units)  # lit -> cid (or 0 if assumed)
        order = []
        changed = True
        while changed:
            changed = False
            for idx, cl in enumerate(clauses, 1):
                if any(lit in units for lit in cl):
                    continue
                un = [lit for lit in cl if -lit not in units]
                ants = [units[-lit] for lit in cl if -lit in units and units[-lit] != 0]
                if len(un) == 0:
                    return ants + [idx], units
                if len(un) == 1:
                    u = un[0]
                    if u not in units:
                        units[u] = idx
                        order.append((u, idx))
                        changed = True
        return None, units

    def refute(assumptions):
        nonlocal next_id
        # Derive the clause [-a for a in assumptions] as a RUP lemma via unit propagation
        extra = {a: 0 for a in assumptions}
        # Track full derivation chain for unit propagations
        units = dict(extra)
        reason = {}  # lit -> clause_idx
        while True:
            conflict = None
            progressed = False
            for idx, cl in enumerate(clauses, 1):
                if any(lit in units for lit in cl):
                    continue
                un = [lit for lit in cl if -lit not in units]
                if len(un) == 0:
                    conflict = idx
                    break
                if len(un) == 1:
                    u = un[0]
                    units[u] = idx
                    reason[u] = idx
                    progressed = True
            if conflict is not None:
                # Collect hints in reverse topological order of unit propagations needed
                needed = []
                seen = set()
                stack = [conflict]
                while stack:
                    cid = stack.pop()
                    if cid in seen:
                        continue
                    seen.add(cid)
                    needed.append(cid)
                    for lit in clauses[cid - 1]:
                        if -lit in reason:
                            stack.append(reason[-lit])
                # Emit hints in forward propagation order (dependencies before conflict)
                hints = list(reversed(needed))
                lemma = [-a for a in assumptions]
                clauses.append(lemma)
                cid = next_id
                next_id += 1
                lits_s = (" ".join(map(str, lemma)) + " ") if lemma else ""
                proof.append(f"{cid} {lits_s}0 {' '.join(map(str, hints))} 0")
                return cid
            if not progressed:
                # Branch on an unassigned variable
                branch_v = next((v for v in range(1, max_var + 1) if v not in units and -v not in units), None)
                if branch_v is None:
                    raise RuntimeError(f"Formula is SAT: {cnf_path}")
                refute(assumptions + [branch_v])
                refute(assumptions + [-branch_v])
                # Now both lemmas are in `clauses`, so unit propagation under `assumptions` finds conflict!

    refute([])
    return "\n".join(proof) + "\n"


def main():
    if not VMC.is_file():
        raise SystemExit(f"Missing binary: {VMC} (run `lake build` first)")

    with tempfile.TemporaryDirectory(prefix="vmc-smoke-") as td:
        tmp = Path(td)

        # 1. Safe 1-latch circuit: q' = q (init 0), bad = q (lit 2)
        safe_aag = tmp / "safe.aag"
        safe_aag.write_text("aag 1 0 1 0 0 1\n2 2\n2\n")
        expect(0, run_vmc("info", safe_aag), "info safe.aag")
        expect(0, run_vmc("aag", safe_aag), "aag safe.aag")

        # 2. Unsafe 1-latch circuit: 1 input (2), 1 latch q (4, next=2), bad = q (4)
        unsafe_aag = tmp / "unsafe.aag"
        unsafe_aag.write_text("aag 2 1 1 0 0 1\n2\n4 2\n4\n")
        good_cex = tmp / "good.cex"
        good_cex.write_text("1\nb0\n0\n1\n0\n.\n")
        bad_cex = tmp / "bad.cex"
        bad_cex.write_text("1\nb0\n0\n0\n0\n.\n")
        expect(0, run_vmc("cex", unsafe_aag, good_cex), "cex valid witness")
        expect(1, run_vmc("cex", unsafe_aag, bad_cex), "cex invalid witness rejected")

        # 3. Direct CNF/LRAT verification + tampered LRAT rejection
        cnf = tmp / "unsat.cnf"
        cnf.write_text("p cnf 1 2\n1 0\n-1 0\n")
        good_lrat = tmp / "good.lrat"
        good_lrat.write_text("3 0 1 2 0\n")
        bad_lrat = tmp / "bad.lrat"
        bad_lrat.write_text("3 0 1 0\n")
        expect(0, run_vmc("cnf", cnf, good_lrat), "cnf valid LRAT")
        expect(1, run_vmc("cnf", cnf, bad_lrat), "cnf tampered LRAT rejected")

        # 4. Inductive invariant proof (inv = !q, i.e., bad output = q = 2 -> output = 3 = !q)
        ind_dir = tmp / "ind"
        ind_dir.mkdir()
        # inv.aag over 1 latch input (lit 2), 1 output (!q = 3)
        (ind_dir / "inv.aag").write_text("aag 1 1 0 1 0\n2\n3\n")
        expect(0, run_vmc("obligations", "ind", safe_aag, ind_dir), "obligations ind")
        for name in ("init", "step", "safe"):
            (ind_dir / f"{name}.lrat").write_text(solve_lrat(ind_dir / f"{name}.cnf"))
        expect(0, run_vmc("ind", safe_aag, ind_dir), "ind valid proof")
        # Tamper invariant to constant true (output = 1) -> must reject
        (ind_dir / "inv.aag").write_text("aag 1 1 0 1 0\n2\n1\n")
        expect(1, run_vmc("ind", safe_aag, ind_dir), "ind weakened invariant rejected")

        # 5. COI reduction (2 latches: q=4 drives bad, dead latch r=6 driven by input 2)
        coi_src = tmp / "coi_src.aag"
        coi_src.write_text("aag 3 1 2 0 0 1\n2\n4 4\n6 2\n4\n")
        coi_dir = tmp / "coi"
        coi_dir.mkdir()
        expect(0, run_vmc("coi-reduce", coi_src, coi_dir), "coi-reduce")
        expect(0, run_vmc("coi", coi_src, coi_dir), "coi valid reduction")
        # Corrupt coi.map -> must reject
        (coi_dir / "coi.map").write_text("version 1\n")
        expect(1, run_vmc("coi", coi_src, coi_dir), "coi corrupted map rejected")

        # 6. Single-obligation vmc-bundle-v1 compose bundle (valid + tampered)
        comp_dir = tmp / "comp"
        (comp_dir / "goal").mkdir(parents=True)
        (comp_dir / "top.aag").write_text(safe_aag.read_text())
        (comp_dir / "goal/circuit.aag").write_text(safe_aag.read_text())
        (comp_dir / "goal/inv.aag").write_text("aag 1 1 0 1 0\n2\n3\n")
        manifest = {
            "format": "vmc-bundle-v1",
            "top": "top.aag",
            "obligations": [
                {
                    "id": "goal",
                    "hop": 0,
                    "circuit": "goal/circuit.aag",
                    "proofs": "goal",
                    "witness": "goal/inv.aag",
                    "latches": [2],
                    "inputs": [],
                    "deps": [],
                    "now": [],
                }
            ],
            "lift": ["goal"],
        }
        mpath = comp_dir / "manifest.json"
        mpath.write_text(json.dumps(manifest, indent=2) + "\n")
        expect(0, run_vmc("obligations", "compose", mpath), "obligations compose")
        for cnf_f in sorted(comp_dir.rglob("*.cnf")):
            cnf_f.with_suffix(".lrat").write_text(solve_lrat(cnf_f))
        expect(0, run_vmc("compose", mpath), "compose valid bundle")
        # Tamper goal/inv.aag -> must reject
        (comp_dir / "goal/inv.aag").write_text("aag 1 1 0 1 0\n2\n1\n")
        expect(1, run_vmc("compose", mpath), "compose tampered bundle rejected")

        # 7. compose-cex blame (valid + tampered)
        blame_dir = tmp / "blame"
        (blame_dir / "goal").mkdir(parents=True)
        (blame_dir / "top.aag").write_text(unsafe_aag.read_text())
        (blame_dir / "goal/circuit.aag").write_text(unsafe_aag.read_text())
        bmanifest = {
            "format": "vmc-bundle-v1",
            "top": "top.aag",
            "obligations": [
                {
                    "id": "goal",
                    "hop": 0,
                    "circuit": "goal/circuit.aag",
                    "proofs": "goal",
                    "guarantee": [5],
                    "latches": [4],
                    "inputs": [2],
                    "deps": [],
                    "now": [],
                }
            ],
            "lift": ["goal"],
        }
        bmpath = blame_dir / "manifest.json"
        bmpath.write_text(json.dumps(bmanifest, indent=2) + "\n")
        expect(0, run_vmc("compose-cex", bmpath, "goal", good_cex), "compose-cex valid blame")
        expect(1, run_vmc("compose-cex", bmpath, "goal", bad_cex), "compose-cex invalid witness rejected")
        # Placement attack: substitute goal/circuit.aag with safe circuit -> must reject!
        (blame_dir / "goal/circuit.aag").write_text("aag 2 1 1 0 0 1\n2\n4 4\n4\n")
        expect(1, run_vmc("compose-cex", bmpath, "goal", good_cex), "compose-cex substituted circuit rejected")

        # 8. A circuit with 200000 gates in a chain, on a 256 KB stack: reading and checking a
        # circuit takes a stack that does not grow with the number or the depth of its gates
        chain = tmp / "chain.aig"
        chain.write_bytes(chain_aig(200000))
        small = {"LEAN_STACK_SIZE_KB": "256"}
        expect(0, run_vmc("info", chain, env=small), "info large circuit on a small stack")
        chain_dir = tmp / "chain"
        expect(0, run_vmc("coi-reduce", chain, chain_dir, env=small), "coi-reduce large circuit on a small stack")
        expect(0, run_vmc("coi", chain, chain_dir, env=small), "coi large circuit on a small stack")

    print("ALL VMC-CHECK SMOKE TESTS PASSED")


if __name__ == "__main__":
    main()
