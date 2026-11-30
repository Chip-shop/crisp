#!/usr/bin/env python3
"""Generate the PLENA-specific 87-property ledger and daily report.

Run an import with --root CRISP --evidence-dir RUN --output-dir PREVIEW.
Each selected original-model run provides one progress-*.tsv either in RUN
or in RUN/crisp-out/TASK, plus stdout.log, versions.txt and time.txt in RUN.
The log records the journal path and options, versions.txt records the full
Crisp and hw-cbmc SHAs, and time.txt records wall_s, peak_RSS_KiB and rc.
The waveform named in a refuted final must be present alongside its journal.

Use --manual-updates TSV with a property column and any of vacuous,
other_evidence, alternative_evidence, detail, next_action, eta_utc or
work_status. Blank annotation cells leave the field as generated.
Use --verified-outcomes TSV for a batch of previously reviewed conclusions.
"""

import argparse
import csv
import datetime as dt
import re
from collections import Counter, defaultdict
from contextlib import ExitStack
from fnmatch import fnmatchcase
from hashlib import sha256
from pathlib import Path
from tempfile import NamedTemporaryFile

from import_runs import (
    NEVER_TRIGGERED, RANK, TRIGGERED, UNCHECKED, apply_annotations, import_directory, merge_vacuity,
    normalize_ledger_vacuity, validate_vacuity,
)


def arguments():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--root', type=Path, help='Crisp tree holding the PLENA inputs and retained evidence')
    parser.add_argument('--ledger', type=Path, help='baseline TSV, defaults to docs/ref/plena-original-spec.tsv')
    parser.add_argument('--report', type=Path, help='report path, defaults to ~/docs/report/crisp-plena-original-spec.md')
    parser.add_argument('--stamp', help='fixed report timestamp for a replay, YYYY-MM-DD HH:MM UTC')
    parser.add_argument('--csr-kind', '--csr-reset-kind', action='store_true',
                        help='refresh the reset_no_* and csr_c_set_* rows from retained proofs')
    parser.add_argument('--evidence-dir', type=Path, action='append', default=[],
                        help='completed, reviewed original PLENA run to import; repeat for multiple runs')
    parser.add_argument('--manual-updates', type=Path, help='optional TSV of reviewed ledger annotations')
    parser.add_argument('--verified-outcomes', type=Path, help='explicit approved outcomes TSV for refresh or replay')
    output = parser.add_mutually_exclusive_group()
    output.add_argument('--output-dir', type=Path, help='write candidate files to this existing directory')
    output.add_argument('--apply', action='store_true', help='write imported updates to the ledger and report paths')
    args = parser.parse_args()
    if args.evidence_dir or args.manual_updates:
        if args.csr_kind:
            parser.error('--csr-kind cannot be combined with imported updates')
        if not (args.output_dir or args.apply):
            parser.error('imported updates require --output-dir or --apply')
    if args.stamp:
        try:
            parsed = dt.datetime.strptime(args.stamp, '%Y-%m-%d %H:%M UTC')
            if parsed.strftime('%Y-%m-%d %H:%M UTC') != args.stamp:
                raise ValueError(args.stamp)
        except ValueError:
            parser.error('--stamp must be YYYY-MM-DD HH:MM UTC')
    return parser, args


PARSER, ARGS = arguments() if __name__ == '__main__' else (None, None)
ROOT = ARGS.root.resolve() if ARGS and ARGS.root else Path(__file__).resolve().parents[2]
REF = ROOT / 'docs/ref'
LEGACY_EVIDENCE = ROOT / 'experiment/crisp-spec-sol2-high/plena-original-spec'
NEON = REF / 'evidence/spec27/c624bdb4-fe6f8ac1-5b05cad2214d'
CHIP = ROOT / 'bench/hard/plena-rtl-chip'
SOL = ROOT / 'experiment/crisp-engineer-sol1-high'
INT_MEMORY_PDR = SOL / 'spec44-gitlink/pdr-replay/int_memory/run-fd5ef342'
INT_MEMORY_OFFICIAL = SOL / 'spec43-gitlink/pdr-replay/int_memory/run-83e914af'
PRIORITY_PDR = SOL / 'spec44-gitlink/pdr-replay/priority-34'
VECTOR_QUEUE = SOL / 'spec44-gitlink/pdr-replay/vector-quantifiers-d10/manifest.tsv'
VECTOR_RUNS = SOL / 'spec43-gitlink/pdr-replay/vector-quantifiers-d10'
R4_RUNS = SOL / 'spec43-gitlink/pdr-replay/ext-r4-bmc-d10'
R4_PROP = 'ext_20260801_spec.ext_r4_mask_op_not_issued'
R4_AUDIT = REF / 'evidence/spec27/ext-r4-mask-op-vcd-opus-audit.md'
R4_SAMPLES = ROOT / 'experiment/crisp-engineer-opus2-high/ext-r4/vcd-steps.tsv'
SPEC44 = ROOT / 'docs/spec/44-plena-original-spec-completion.md'
SPEC43_TRIAL = ROOT / 'experiment/ebmc-engineer-sol2-high/spec43-disabled-sequence/whole-audit-20g/summary.tsv'
INT_MEMORY = 'plena_isa_chip_int_memory.s_st_ld_int__chip_readback'
INT_STARTUP_GROUPS = {
    'plena_isa_chip_int_memory', 'plena_isa_chip_int_preserve_g1', 'plena_isa_chip_int_effects',
}
PROD = ROOT / 'experiment/crisp-engineer-astra2-xhigh/s21-final-evidence/final-111ac072'
OLD = ROOT / 'experiment/crisp-engineer-opus1-xhigh/spec20-chip'
HISTORY = ROOT / 'experiment/crisp-spec-astra1-xhigh/spec20-chip/crisp-vs-ebmc.tsv'
EVIDENCE = REF / 'evidence/plena-original-spec'
VERIFIED_OUTCOMES = ARGS.verified_outcomes if ARGS and ARGS.verified_outcomes else EVIDENCE / 'verified-outcomes.tsv'
PROJECT_DECISIONS = EVIDENCE / 'decisions.tsv'
DECISION7_BATCH = SOL / 'decision7-batch/verified-outcomes.tsv'
DECISION8_BATCH = SOL / 'decision8-batch/verified-outcomes.tsv'
LOCAL_PDR_QUEUE = EVIDENCE / 'local-pdr-queue.tsv'
LOCAL_PDR_ATTEMPTS = EVIDENCE / 'local-pdr-attempts.tsv'
LOCAL_PDR_STARTS = EVIDENCE / 'local-pdr-starts.tsv'
FP0_CUT_REPORT = REF / 'spec27-fp0-read-zero-cut.md'
FP0_CUT_PROGRESS = REF / 'evidence/spec27/fp0-read-zero-094d7e4d/evidence/progress-0vhNgg.tsv'
FP0_BMC = REF / 'evidence/spec27/fp0-bmc-d5-pr57'
GP0_BMC = REF / 'evidence/spec27/gp0-bmc-d5-pr57'
GP0_CUT_RUN = SOL / 'spec44-gp0-cut.75JgZ7/gp0_cut'
GP0_CUT_REPORT = REF / 'spec44-gp0-read-zero-cut.md'
GP0_PROGRAM = ROOT / 'experiment/crisp-engineer-sol2-high/s27-int-second/gp0-program'
GP0_PROGRAM_AUDIT = REF / 'evidence/spec27/gp0-program-independent-audit.md'
STORE_CUT_REPORT = REF / 'spec27-int-store-cut.md'
STORE_CUT_RUN = ROOT / 'experiment/crisp-engineer-sol2-high/s27-int-second/store-cut/evidence'
STORE_OBLIGATIONS_REPORT = REF / 'spec27-int-store-obligations.md'
STORE_OBLIGATIONS_RUN = STORE_CUT_RUN.parents[1] / 'store-obligations'
STORE_PROGRAM = STORE_CUT_RUN.parents[1] / 'store-program'
STORE_CLOSURE = ROOT / 'experiment/crisp-engineer-neon1-xhigh/spec44/store-closure/NATIVE_EBMC_CRITERIA.txt'
STORE_SCALE = REF / 'evidence/spec27/store-yices-scale-83e914af/SUMMARY.txt'
STORE_FIXED = STORE_CUT_RUN.parents[1] / 'fixed-store-68-69'
STORE_TOTALITY_TRIAGE = REF / 'ebmc-store-totality-triage.md'
STORE_SPEC16_REPORT = REF / 'ebmc-spec16-store-fixed-edge-solver.md'
INT_MEMORY_LOCAL_REPORT = REF / 'spec44-int-memory-local-obligations.md'
INT_MEMORY_LIFT_AUDIT = REF / 'evidence/spec27/s-st-ld-int-readback-opus-audit.md'
INT_MEMORY_FIRST_FILL = STORE_CUT_RUN.parents[1] / 'int-memory-first-fill'
INT_MEMORY_LOCAL_INPUTS = INT_MEMORY_FIRST_FILL.with_name('int-memory-obligations')
INT_MEMORY_LOCAL_RESULTS = INT_MEMORY_LOCAL_INPUTS / 'proof-results.tsv'
G1_PROGRAMS = SOL / 'spec44-g1-program.SZDRgZ'
G1_OBLIGATIONS = SOL / 'spec44-g1-obligations.2Ulh37'
G1_OBLIGATIONS_REPORT = REF / 'spec44-g1-obligations.md'
G1_LIFT_AUDIT = REF / 'evidence/spec27/g1-add-lui-obligations-audit.md'
SUB_OBLIGATIONS = STORE_CUT_RUN.parents[1] / 'sub-obligations'
ADDI_OBLIGATIONS = SUB_OBLIGATIONS.with_name('addi-obligations')
ADDI_LIFT_AUDIT = REF / 'evidence/spec27/g2-addi-obligations-audit.md'
ADDI_OPUS_AUDIT = REF / 'evidence/spec27/g2-addi-obligations-opus-audit.md'
LOOP_START_OBLIGATIONS = SUB_OBLIGATIONS.with_name('loop-start-obligations')
LOOP_START_LIFT_AUDIT = REF / 'evidence/spec27/g2-loop-start-obligations-audit.md'
LOOP_END_OBLIGATIONS = SUB_OBLIGATIONS.with_name('loop-end-obligations')
LOOP_END_LIFT_AUDIT = REF / 'evidence/spec27/g2-loop-end-obligations-opus-audit.md'
LOOP_END_LAYOUT_AUDIT = REF / 'evidence/spec27/g2-loop-end-layout-candidate-opus.md'
LOAD_OBLIGATIONS = SUB_OBLIGATIONS.with_name('load-obligations')
LOAD_LIFT_AUDIT = REF / 'evidence/spec27/s-ld-int-obligations-opus-audit.md'
ADD_FORWARD_AUDIT = REF / 'evidence/spec27/s-add-int-dependent-forwarding-opus-audit.md'
ADD_FORWARD_RESULTS = SUB_OBLIGATIONS.with_name('add-forward-obligations')
ADD_FORWARD_LIFT_AUDIT = REF / 'evidence/spec27/add-forward-obligations-opus-audit.md'
ADD_INT_CHIP_AUDIT = REF / 'evidence/spec27/s-add-int-result-chip-refuted-opus.md'
ADD_INT_CHIP_RUN = ROOT / 'experiment/crisp-engineer-opus2-high/s-add-int-chip'
SCALAR_GP0_SIX_AUDIT = REF / 'evidence/spec27/scalar-int-gp0-forward-six-opus.md'
SCALAR_GP0_SIX_RUN = ADD_INT_CHIP_RUN.with_name('s-int-gp0')
SCALAR_LIFT_FINAL = REF / 'evidence/spec27/scalar-three-lift-final-review-opus.md'
SCALAR_LIFT_INDEPENDENT = REF / 'evidence/spec27/scalar-three-split-independent-review-sol1.md'
SCALAR_CHIP_WITNESS = REF / 'evidence/spec27/scalar-three-chip-witness-opus.md'
SCALAR_LOOP_END_WITNESS = REF / 'evidence/spec27/c-loop-end-result-skid-witness-opus.md'
COMP_ADDR_WITNESS = REF / 'evidence/spec27/comp-addr-split-review-and-witness-opus.md'
G2_LOOP_END_WITNESS = REF / 'evidence/spec27/g2-loop-end-other-register-chip-witness-opus.md'
ADDR2_FIRST_FILL = SUB_OBLIGATIONS.with_name('addr2-first-fill')
ADDR2_OBLIGATIONS = SUB_OBLIGATIONS.with_name('addr2-obligations')
ADDR2_LIFT_AUDIT = REF / 'evidence/spec27/addr2-obligations-opus-audit.md'
PASS_ADDR2_AUDIT = REF / 'evidence/spec27/pass-addr-2-chip-reads-opus-audit.md'
COMP_ADDR2_AUDIT = REF / 'evidence/spec27/comp-addr-2-address-data-opus-audit.md'
VECTOR_SUB_VV = 'plena_isa_chip_vector_fp12.v_sub_vv__chip_result_2'
VECTOR_SUB_REPLAY = SOL / 'spec44-vector-sub-vv-replay'
VECTOR_SUB_AUDIT = REF / 'evidence/spec27/v-sub-vv-replay-neon-audit.md'
VECTOR_SUB_VF_AUDIT = REF / 'evidence/spec27/v-sub-vf-chip-result-replay-opus.md'
VECTOR_SUB_VF_RUNS = ROOT / 'experiment/crisp-engineer-opus2-high'
VECTOR_ADD_MUL_RUNS = SOL / 'spec44-vector-add-mul-replay'
VECTOR_ADD_MUL_REPORT = REF / 'spec44-vector-add-mul-top-replay.md'
VECTOR_ADD_MUL_CASES = (
    ('add-vv', '1', '82', '84'),
    ('add-vf', '1', '82', '84'),
    ('mul-vv', '3', '80', '82'),
    ('mul-vf', '3', '80', '82'),
)
VECTOR_SWEEP_AUDIT = REF / 'evidence/spec27/vector-six-operand-sweep-opus.md'
VECTOR_SWEEP_RUN = VECTOR_SUB_VF_RUNS / 'vec-sweep'
VECTOR_SWEEP_CASES = (
    'v_add_vv__chip_result_1', 'v_add_vf__chip_result_1', 'v_mul_vv__chip_result_3',
    'v_mul_vf__chip_result_3', 'v_sub_vf__chip_result_2', 'v_sub_vf__chip_result_9',
)
VECTOR_RECI = 'plena_isa_chip_vector_fp12.v_reci_v__chip_result_5'
RECI_LEAF_AUDIT = REF / 'evidence/spec27/v-reci-v-undriven-audit-neon.md'
RECI_LEAF = ROOT / 'experiment/crisp-engineer-neon1-xhigh/spec44/reci-leaf-diag/out'
RECI_CHIP_D72 = RECI_LEAF.parent.with_name('reci-chip-d72') / 'out'
RECI_CHIP_D72_AUDIT = REF / 'evidence/spec27/v-reci-v-chip-d72-run-neon.md'
RECI_FIXED_D72 = SOL / 'spec44-vector-reci-fixed-d72'
RECI_UNDRIVEN_AUDIT = REF / 'evidence/spec27/v-reci-v-undriven-refuted-opus.md'
RECI_UNDRIVEN_RUN = ROOT / 'experiment/crisp-engineer-opus2-high/reci-undriven-chip'
MUL_OBLIGATIONS = SUB_OBLIGATIONS.with_name('mul-obligations')
MUL_LIFT_AUDIT = REF / 'evidence/spec27/g2-mul-obligations-audit.md'
SUB_PROGRAM = SUB_OBLIGATIONS.with_name('sub-program')
SUB_LIFT_AUDIT = REF / 'evidence/spec27/g2-sub-obligations-audit.md'
FIRST_FILL = SUB_OBLIGATIONS.with_name('first-fill')
FIRST_FILL_STORE_SUB_AUDIT = REF / 'evidence/spec27/first-fill-store-sub-audit.md'
FIRST_FILL_G1 = FIRST_FILL.with_name('first-fill-g1')
FIRST_FILL_G2 = FIRST_FILL.with_name('first-fill-g2')
FIRST_FILL_LOOP_START = FIRST_FILL.with_name('first-fill-loop-start')
FIRST_FILL_LOOP_END = FIRST_FILL.with_name('first-fill-loop-end')
FIRST_FILL_LOOP_END_A = FIRST_FILL.with_name('first-fill-loop-end-a')
FIRST_FILL_MUL = FIRST_FILL.with_name('first-fill-mul')
FIRST_FILL_LOAD = FIRST_FILL.with_name('first-fill-load')
FIRST_FILL_ADD_FORWARD = FIRST_FILL.with_name('first-fill-add-forward')
EXP_REPEAT_REPORT = REF / 'ebmc-spec12-abortable-repeat.md'
EXP_SPOT_WINDOW = ROOT / 'experiment/ebmc-engineer-sol2-high/spec14-fp-exp-spot/frozen-prototype'
EXP_SPOT_RELEASE = REF / 'ebmc-spec14-fp-exp-spot.md'
FP_EXP_ISOLATION_REPORT = REF / 'spec44-fp-exp-isolation.md'
FP_EXP_ISOLATION_RUN = SOL / 'spec44-fp-exp-isolation.aiOCkK'
FP_EXP_INDUCTION_REPORT = REF / 'spec44-fp-exp-induction.md'
FP_EXP_INDUCTION_RUN = SOL / 'spec44-fp-exp-induction.k5cDBC'
FP_EXP_MIN_REPORT = REF / 'spec44-fp-exp-min-control.md'
FP_EXP_DECOMPOSITION = REF / 'spec44-fp-exp-control-decomposition.md'
FP_EXP_C21 = SOL / 'spec44-fp-exp-c21/c21/stdout.txt'
FP_EXP_MIN_RUN = SOL / 'spec44-fp-exp-min-control.powb3F/fp_exp_minimum'
FP_PRESERVE_PREFIX = SUB_OBLIGATIONS.with_name('fp-preserve-prefix')
FP_PRESERVE_RECEIVED = SUB_OBLIGATIONS.with_name('fp-preserve-prefix-received')
FP_PRESERVE_FP_STALL = SUB_OBLIGATIONS.with_name('fp-preserve-prefix-fp-stall')
FP_PRESERVE_MATRIX_CW = SUB_OBLIGATIONS.with_name('fp-preserve-prefix-matrix-cw')
FP_PRESERVE_WRITE_REDUCTION = SUB_OBLIGATIONS.with_name('fp-preserve-prefix-write-reduction')
FP_PRESERVE_PREFIX_AUDIT = REF / 'evidence/spec27/fp-preserve-d24-witness-opus-audit.md'
FP_PRESERVE_RECEIVED_AUDIT = REF / 'evidence/spec27/fp-preserve-d24-received-witness-opus-audit.md'
FP_PRESERVE_MATRIX_CW_AUDIT = REF / 'evidence/spec27/fp-preserve-d24-matrix-cw-witness-opus-audit.md'
FP_PRESERVE_WRITE_REDUCTION_AUDIT = REF / 'evidence/spec27/fp-write-request-reduction-gating-opus-audit.md'
FP_PRESERVE_LONG_PDR = SUB_OBLIGATIONS.with_name('fp-preserve-prefix-unbounded') / 'common-pdr-1800'
FP_MAP_READBACK_LONG_PDR = SUB_OBLIGATIONS.with_name('fp-map-readback-bad') / 'pdr-1800'
FP_GATED_PREFIX = SUB_OBLIGATIONS.with_name('fp-gate-ag')
FP_STALE_DRAIN_AUDIT = REF / 'evidence/spec27/fp-stale-drain-lemma-opus.md'
LOOP_ZERO_PROGRAM = STORE_CUT_RUN.parents[1] / 'loop-zero-program'
LOOP_ZERO_REPORT = REF / 'spec44-loop-zero-program.md'
LOOP_ZERO_ALIGNED = LOOP_ZERO_PROGRAM / 'loop-back-refill-gap/window.tsv'
LOOP_ZERO_REFUTED = 'plena_isa_chip_int_effects.c_loop_end__chip_zero_stays_zero'
LOOP_ZERO_REFUTED_AUDIT = REF / 'evidence/spec27/loop-zero-ext-cut-chip-refuted-opus.md'
LOOP_ZERO_REFUTED_RUN = ROOT / 'experiment/crisp-engineer-opus2-high/loop-zero-ext/chip-replay-nostall2'
SPEC27_LIFT_REVIEW = EVIDENCE / 'spec27-lift-review.tsv'
SPEC27_LIFT_REPORT = REF / 'spec27-local-proof-lift-review.md'
SCALAR_WINDOWS = EVIDENCE / 'scalar-readback-window.tsv'
CHIP_REFRESH = REF / 'evidence/spec44-chip'
CSR_RESET_CONTRAST = CHIP_REFRESH / 'csr-2cycle-reset-contrast'
CSR_KIND_RUN = SOL / 'csr-reset-unbounded-20261123'
CSR_STABLE_KIND = SOL / 'csr-stable-unbounded-071da178/outcomes.tsv'
CHIP_SPECIAL = ROOT / 'experiment/crisp-engineer-sol2-high/s44'
FP_WINDOWS = CHIP_SPECIAL / 'fp-window-review/windows.tsv'
FP_WINDOWS_REPORT = REF / 'spec44-fp-antecedent-windows.md'
INT_COVER_QUEUE = CHIP_SPECIAL / 'int-covers/plan.tsv'
INT_COMMON_COVER = CHIP_SPECIAL / 'int-covers/runs/common/try-001/result.tsv'
INT_COVER_PAUSE = CHIP_SPECIAL / 'int-covers/pause.tsv'
INT_WINDOWS = CHIP_SPECIAL / 'int-covers/windows.tsv'
INT_WINDOWS_REPORT = REF / 'spec44-int-antecedent-windows.md'
INT_G2_WINDOWS = CHIP_SPECIAL / 'int-g2-interface-review/windows.tsv'
INT_G2_REPORT = REF / 'spec44-int-g2-interface-antecedents.md'
VECTOR_EXP = 'plena_isa_chip_vector_fp12.v_exp_v__chip_result_4'
VECTOR_EXP_CUT_REPORT = REF / 'spec44-vector-exp-local-safety.md'
VECTOR_EXP_G5 = SOL / 'spec44-vector-exp-cut/g5-word/g5.jstXZJmg'
VECTOR_EXP_TOP_REPORT = REF / 'spec44-vector-exp-top-replay.md'
VECTOR_EXP_TOP_AUDIT = REF / 'evidence/spec27/v-exp-v-chip-result-4-wiring-audit.md'
VECTOR_EXP_TOP_EXACT = SOL / 'spec44-vector-exp-top-g5'
VECTOR_EXP_TOP_RESULTS = VECTOR_EXP_TOP_EXACT / 'results.tsv'
VECTOR_REDUCTION_MASKED = SOL / 'spec44-vector-reduction-masked'
VECTOR_REDUCTION_MASKED_REVIEW = VECTOR_REDUCTION_MASKED / 'independent-review.tsv'
VECTOR_REDUCTION_MASKED_REPORT = REF / 'spec44-vector-reduction-masked-replay.md'
VECTOR_SPEC13_EXP = ROOT / 'experiment/ebmc-engineer-sol1-high/spec13-yices-packed-past/chip-exp'
VECTOR_SPEC13_GATE = VECTOR_SPEC13_EXP.with_name('release-final') / 'log/audit.log'
VECTOR_SPEC13_REBASED_GATE = VECTOR_SPEC13_EXP.with_name('release-rebased') / 'log/audit.log'
VECTOR_SPEC13_SUM = VECTOR_SPEC13_EXP.with_name('chip-sum')
VECTOR_SPEC13_MAX = VECTOR_SPEC13_EXP.with_name('chip-max')
VECTOR_SPEC13_RELEASE = REF / 'ebmc-spec13-yices-packed-past.md'
VECTOR_SPEC13_REBASE = VECTOR_SPEC13_EXP.with_name('log') / 'rebase-range-diff'
VECTOR_LATE_QUANTIFIER = {
    VECTOR_EXP,
    'plena_isa_chip_vector_fp12.v_red_sum__chip_reduction_result',
    'plena_isa_chip_vector_fp12.v_red_max__chip_reduction_result',
}
KINDS_RESET_CASES = {
    'plena_kinds_chip_l1_spec.pm_prefetch_valid_reset',
    'plena_kinds_chip_l1_spec.pv_prefetch_valid_reset',
}
KINDS_ACTIVE = ROOT / (
    'experiment/crisp-engineer-neon1-xhigh/spec44-chip/runs/'
    '8c9c1135-fe6f8ac1-63d083f9f46e/plena_kinds_chip_l1_spec__rem2'
)
KINDS_ARCHIVE = CHIP_REFRESH / '8c9c1135-fe6f8ac1-63d083f9f46e/logs/interrupted'
KINDS_INTERRUPTED = KINDS_ARCHIVE.parents[1] / 'interrupted.tsv'
TAIL_EVIDENCE = KINDS_INTERRUPTED.parent / 'tail-evidence'
KINDS_TAIL = TAIL_EVIDENCE / 'kinds_l1_rem2'
TAIL_CONSOLIDATION = TAIL_EVIDENCE / 'tail_witness_consolidation.tsv'
PM_PDR_TRIAL = REF / 'evidence/spec27/pr55-83e914af-pm-prefetch-short-trial'
PM_CONE_REPORT = REF / 'spec44-pm-reset-cone.md'
PM_CONE_ARCHIVE = EVIDENCE / 'pm-reset-cone-094d7e4d'
PM_LASSO_TRIAL = ROOT / 'experiment/crisp-engineer-neon1-xhigh/spec27/pm-lasso-diag'
PM_LASSO_ARCHIVE = REF / 'evidence/spec27/pm-lasso8-diag-83e914af/SUMMARY.txt'
RST_LASSO = REF / 'evidence/spec27/pm-lasso1-b0-83e914af'
RST_LASSO_RUN = PM_LASSO_TRIAL.with_name('pm-lasso1-b0-diag')
PWRITE_LASSO = REF / 'evidence/spec27/pwrite-ready-lasso1-b0-83e914af'
PWRITE_LASSO_RUN = PM_LASSO_TRIAL.with_name('pwrite-ready-lasso1-b0')
EXT_R8_LASSO = REF / 'evidence/spec27/ext-r8-avalid-lasso1-b0-83e914af'
EXT_R8_LASSO_RUN = PM_LASSO_TRIAL.with_name('ext-r8-avalid-lasso1-b0')
EXT_ATOMIC_PROOF = LEGACY_EVIDENCE / 'ext-r8-atomic-proof'
EXT_ATOMIC_REPORT = REF / 'spec44-ext-r8-atomic-safety.md'
EXT_ATOMIC_TIMEOUT = REF / 'evidence/spec27/ext-r8-accept-lasso2-b0-83e914af/SUMMARY.txt'
EXT_ATOMIC_LOOP1_TIMEOUT = REF / 'evidence/spec27/ext-r8-accept-loop1-replay-83e914af/SUMMARY.txt'
EXT_ATOMIC_BMC = REF / 'evidence/spec27/ext-r8-accept-bmc-d2-pr57'
PV_CONE_RUN = LEGACY_EVIDENCE / 'pv-reset-cone'
PV_CONE_REPORT = REF / 'spec44-pv-prefetch-reset-cone.md'
PV_CONE_AUDIT = REF / 'evidence/spec27/pv-prefetch-reset-cone-audit.md'
SCALAR_STARTUP = 'plena_isa_chip_scalar'
ADD_INT_CHIP = SCALAR_STARTUP + '.s_add_int__chip_result'
FLOAT_BATCH = 'plena_isa_chip_fp'
FLOAT_ZERO = FLOAT_BATCH + '.fp0__chip_zero'
FLOAT_MAP = FLOAT_BATCH + '.s_map_v_fp__chip_first_element'
FLOAT_READBACK = FLOAT_BATCH + '.s_st_ld_fp__chip_readback'
FLOAT_MAX_PRESERVE = 'plena_isa_chip_fp_preserve.s_max_fp__chip_other_register'
FLOAT_MAX_RESULT = FLOAT_BATCH + '.s_max_fp__chip_result'
FLOAT_SQRT_RESULT = FLOAT_BATCH + '.s_sqrt_fp__chip_result'
FLOAT_CASE_B_PRESERVE = tuple(
    f'plena_isa_chip_fp_preserve.s_{op}_fp__chip_other_register'
    for op in ('add', 'sub', 'mul', 'exp', 'reci')
)
FLOAT_COMBINATION_RUNS = Path('experiment/crisp-engineer-opus2-high/fp16-caseB/proof/run')
FLOAT_FWD_LOGS = {
    f'{FLOAT_BATCH}.s_{op}_fp__chip_result': FLOAT_COMBINATION_RUNS / f'fp16n-eq-{op}/out.log'
    for op in ('add', 'sub', 'mul', 'exp', 'reci')
}
FLOAT_FWD_LOGS['plena_isa_chip_fp_preserve.s_sqrt_fp__chip_other_register'] = (
    FLOAT_COMBINATION_RUNS / 'fp16b-eq-sqrt/out.log'
)
FLOAT_CONSEQUENT_RUNS = Path('experiment/crisp-engineer-opus3-high/fp16/run')
FLOAT_FWD_LOGS.update({
    'plena_isa_chip_fp_preserve.s_ld_fp__chip_other_register': FLOAT_CONSEQUENT_RUNS / 'eqcons-ld/out.log',
    'plena_isa_chip_fp_preserve.s_st_fp__chip_registers_unchanged': FLOAT_CONSEQUENT_RUNS / 'eqcons-st/out.log',
})
FP_LONG_PDR_CASES = (
    ('Common c2 for nine FP preservation properties', FP_PRESERVE_LONG_PDR,
     tuple(f'plena_isa_chip_fp_preserve.s_{op}_fp__chip_other_register'
           for op in ('add', 'sub', 'max', 'mul', 'exp', 'reci', 'sqrt', 'ld'))
     + ('plena_isa_chip_fp_preserve.s_st_fp__chip_registers_unchanged',)),
    ('Common t0–t5 for MAP_V first element and FP STORE/LOAD readback', FP_MAP_READBACK_LONG_PDR,
     (FLOAT_MAP, FLOAT_READBACK)),
)
NEON_WRAPPER_TOTALS = {
    'ext_20260801_spec': 1,
    'plena_isa_chip_int_memory': 1,
    'plena_isa_chip_int_preserve_g1': 2,
    'plena_isa_chip_int_effects': 3,
    'plena_kinds_chip_l1_spec': 2,
    'plena_isa_chip_int_preserve_g2': 5,
    'plena_isa_chip_interface_effects': 5,
    SCALAR_STARTUP: 8,
    'plena_isa_chip_fp_preserve': 9,
    FLOAT_BATCH: 10,
}
VECTOR_BITWUZLA = LEGACY_EVIDENCE / 'vector-exp-bitwuzla-fd5ef342-d27'
LEDGER = ARGS.ledger.resolve() if ARGS and ARGS.ledger else REF / 'plena-original-spec.tsv'
REPORT = (ARGS.report.resolve() if ARGS and ARGS.report
          else Path.home() / 'docs/report/crisp-plena-original-spec.md')
FULL_EBMC = 'fe6f8ac1fde706dd0b404f875e9d8ec6cb976ec7'
CRISP_40 = 'c624bdb4c9eab1f9db5a6204e89884eaeea3d568'
CRISP_48 = '111ac07219bb3a056e57c37cc66b884bacae6c25'
CSR = 'plena_csr_reset_spec'
CSR_RESET_NO = f'{CSR}.reset_no_'
CSR_SET = f'{CSR}.csr_c_set_'
RESET = {f'{CSR}.reset_{name}_stable' for name in ('hbm_addr_bank', 'scale_reg', 'stride_reg')}
LATE = {
    'plena_isa_chip_fp.s_exp_fp__chip_result': (31, 32),
    'plena_isa_chip_fp_preserve.s_exp_fp__chip_other_register': (29, 30),
    'plena_isa_chip_vector_fp12.v_exp_v__chip_result_4': (26, 27),
    'plena_isa_chip_vector_fp12.v_red_sum__chip_reduction_result': (34, 35),
    'plena_isa_chip_vector_fp12.v_red_max__chip_reduction_result': (34, 35),
}
LABELS = {
    'proved': 'Unbounded proof',
    'passed': 'Bounded pass',
    'refuted': 'Counterexample',
    'pending': 'Pending',
}
DECISION7_NOTE = 'Item 7 approved (11-23)'
LEGACY_DECISION7_NOTE = '\u7b2c 7 \u6761\u6279\u51c6\uff0811-23\uff09'
# Exact labels from previously published ledgers and archived evidence rows.
LEGACY_LEDGER_LABELS = {
    'Yices \u5230\u9650\uff0c\u539f\u6027\u8d28\u5f85\u7ed3\u7b97': 'Yices reached the limit. Original property pending',
    'd20 \u539f\u65ad\u8a00\u5df2\u901a\u8fc7\uff0c\u5f85\u540c\u754c\u524d\u4ef6\u89c1\u8bc1': 'Original assertion passed at d20. Antecedent witness at the same bound pending',
    '\u4fdd\u7559\u4e24\u6b21\u6709\u9650\u5931\u914d\u53ca\u4e25\u683c\u8ba4\u8bc1\u72b6\u6001': 'Retain both finite mismatches and their strict certification status',
    '\u4fdd\u7559\u5207\u70b9\u8bc1\u660e\u3001\u63a5\u7ebf\u590d\u6838\u4e0e\u539f\u7247\u4e25\u683c\u95ed\u73af\u8bc1\u636e': 'Retain the cut-point proof, wiring review, and strict original-chip loop evidence',
    '\u4fdd\u7559\u5386\u53f2\u6709\u9650\u53cd\u4f8b\u548c\u4e25\u683c\u91cd\u653e OOM \u8bb0\u5f55': 'Retain the historical finite counterexample and the strict replay OOM record',
    '\u4fdd\u7559\u539f\u5305\u88c5\u3001\u5c40\u90e8\u843d\u70b9\u548c\u5047\u8bbe\u4f9b\u6838\u9a8c': 'Retain the original wrapper, local proof point, and assumptions for verification',
    '\u4fdd\u7559\u539f\u5355\u62cd\u7ed3\u679c\u548c\u72ec\u7acb\u4e24\u62cd\u5bf9\u7167': 'Retain the original single-cycle result and independent two-cycle control',
    '\u4fdd\u7559\u539f\u6a21\u578b\u672a\u9a71\u52a8\u8bed\u4e49\u3001\u6709\u9650\u53cd\u4f8b\u53ca\u4e25\u683c\u8ba4\u8bc1\u72b6\u6001': 'Retain original-model undriven semantics, the finite counterexample, and strict certification status',
    '\u4fdd\u7559\u539f\u7247\u53cd\u4f8b\u6ce2\u5f62\u548c\u590d\u9a8c\u8f93\u5165': 'Retain the original-chip counterexample waveform and rerun inputs',
    '\u4fdd\u7559\u539f\u7247\u6709\u9650\u53cd\u4f8b\u53ca\u4e25\u683c\u8ba4\u8bc1\u72b6\u6001': 'Retain the finite original-chip counterexample and strict certification status',
    '\u4fdd\u7559\u5b89\u5168\u8bc1\u660e\u3001\u63a5\u7ebf\u590d\u6838\u4e0e\u539f\u7247\u4e25\u683c\u95ed\u73af\u8bc1\u636e': 'Retain the safety proof, wiring review, and strict original-chip loop evidence',
    '\u4fdd\u7559\u5c40\u90e8\u5b89\u5168\u8bc1\u660e\u3001\u72ec\u7acb\u63a5\u7ebf\u590d\u6838\u548c\u539f\u7247\u4e25\u683c\u95ed\u73af\u8bc1\u636e': 'Retain the local safety proof, independent wiring review, and strict original-chip loop evidence',
    '\u4fdd\u7559\u63d0\u5347\u590d\u6838\u548c\u539f\u7247\u8bc1\u636e': 'Retain the lifting review and original-chip evidence',
    '\u4fdd\u7559\u6574\u8bbe\u8ba1\u5f52\u7eb3\u7ed3\u679c\u548c d10 \u524d\u4ef6\u8bc1\u636e': 'Retain the whole-design induction result and d10 antecedent evidence',
    '\u4fdd\u7559\u6709\u9650\u53cd\u4f8b\u4e0e\u4e25\u683c\u8ba4\u8bc1\u72b6\u6001': 'Retain the finite counterexample and strict certification status',
    '\u4fdd\u7559\u6709\u9650\u5931\u914d\u53ca\u4e25\u683c\u8ba4\u8bc1\u72b6\u6001': 'Retain the finite mismatch and strict certification status',
    '\u4fdd\u7559\u7ed3\u679c\u4e0e\u590d\u9a8c\u547d\u4ee4': 'Retain the result and rerun command',
    '\u539f\u7247\u4eff\u771f\u5df2\u89c1\u5931\u914d\uff0c\u4e25\u683c\u8ba4\u8bc1\u5f85\u8bc1': 'Original-chip simulation showed a mismatch. Strict certification pending',
    '\u539f\u7247\u95ed\u73af\u548c\u5207\u70b9 PDR \u5df2\u8bc1\uff0c\u5f85\u63d0\u5347\u590d\u6838': 'Original-chip loop and cut-point PDR proved. Lifting review pending',
    '\u53cd\u4f8b\u5df2\u6536\u8d26': 'Counterexample recorded',
    '\u5c40\u90e8\u5b89\u5168\u4e49\u52a1\u5df2\u8bc1\uff0c\u63d0\u5347\u53ca\u539f\u7247\u95ed\u73af\u5f85\u8bc1': 'Local safety obligations proved. Lifting and the original-chip loop remain open',
    '\u5df2\u53d6\u8bc1': 'Evidence collected',
    '\u5df2\u6392': 'Scheduled',
    '\u5df2\u7ed3\u7b97': 'Settled',
    '\u5df2\u89e3\u9664\u91cf\u8bcd\u89e3\u6790\u963b\u585e\uff0c\u6b63\u5f0f\u6c42\u89e3\u5224\u5b9a\u5f85\u9a8c\u6536': 'Quantifier parsing unblocked. Official solver verdict awaits acceptance',
    '\u6309\u539f\u65e0\u663e\u5f0f\u590d\u4f4d\u6a21\u578b\u6536\u8d26': 'Recorded under the original model with no explicit reset',
    '\u6309\u7b2c 6 \u6761 a \u6536\u8d26': 'Recorded under item 6a',
    '\u6574\u7247\u65e0\u754c\u5b89\u5168\u6027\u5df2\u8bc1\uff0c\u524d\u4ef6\u65e0\u9650\u5ef6\u62d3\u5f85\u8bc1': 'Whole-chip unbounded safety proved. Infinite extension of the antecedent pending',
    '\u6574\u7247\u65e0\u754c\u5df2\u8bc1': 'Whole-chip unbounded proof complete',
    '\u6574\u8bbe\u8ba1\u65e0\u754c\u5df2\u8bc1': 'Whole-design unbounded proof complete',
    '\u65e0\u663e\u5f0f\u590d\u4f4d': 'No explicit reset',
    '\u6b63\u5f0f\u6709\u754c\u5df2\u53d6\u8bc1\uff0c\u5c40\u90e8\u53cd\u4f8b\u5f85\u539f\u7247\u9a8c\u8bc1': 'Official bounded evidence collected. Local counterexample awaits original-chip validation',
    '\u7b2c 7 \u6761\u6279\u51c6\uff0811-23\uff09': 'Item 7 approved (11-23)',
}
DEADLINE = '2026-11-27'


def rows(path):
    with path.open(encoding='utf-8', newline='') as source:
        yield from csv.DictReader(source, delimiter='\t')


def rel(path):
    path = Path(path)
    return str(path.relative_to(ROOT)) if path.is_absolute() else str(path)


def source_line(path, prop):
    label = prop.rsplit('.', 1)[1]
    pattern = re.compile(r'\b' + re.escape(label) + r'\s*:\s*assert\b')
    lines = [lineno for lineno, line in enumerate(path.read_text().splitlines(), 1) if pattern.search(line)]
    assert len(lines) == 1, (path, prop, lines)
    return lines[0]


def new_row(scope, prop, source, salt, reset):
    return dict(
        scope=scope, property=prop, source=rel(source), source_line=source_line(source, prop),
        salt=rel(salt), reset=reset, verdict='pending', depth='', vacuous=UNCHECKED, historical_cover_sample='',
        engine='', wall_s='', peak_kib='', resource_scope='', crisp_sha='', ebmc_sha='',
        detail='', evidence='', other_evidence='', waveform='', historical='',
        next_action='', eta_utc='', work_status='Scheduled', alternative_evidence='',
    )


def measurement(verdict, engine, depth, wall, peak, basis, crisp, ebmc, detail, evidence, other=''):
    return dict(verdict=verdict, engine=engine, depth=str(depth), wall_s=str(wall), peak_kib=str(peak),
                resource_scope=basis, crisp_sha=crisp, ebmc_sha=ebmc, detail=detail,
                evidence=rel(evidence), other_evidence=rel(other) if other else '')


def final_rows(path):
    return [row for row in rows(path) if row['stage'] == 'final']


def record_pr57_bounded(row, run, depth, detail):
    summary = run / 'SUMMARY.txt'
    if not summary.is_file():
        return
    journal, = run.glob('progress-*.tsv')
    event, = final_rows(journal)
    expected = f'bmc depth {depth}'
    assert (event['property'], event['status'], event['detail']) == (row['property'], 'passed', expected), event
    cli = (run / 'stdout.log').read_text()
    match = re.search(rf"{re.escape(row['property'])}\s+passed\s+(\d+(?:\.\d+)?) s\s+{expected}\s*$", cli, re.M)
    assert match is not None and '0 vacuous, 0 unknown' in cli
    row.update(measurement(
        'passed', 'Crisp / EBMC word-level BMC · Yices', depth, match[1],
        int((run / 'memory.peak').read_text()) // 1024, 'Whole-chip single-target cgroup peak',
        'b16ba9f5aa76da90e58838fb18a97af14681a666', '01f535662700fa1351b5ba0155b1280aaed805d7',
        detail, journal, summary,
    ))
    row['work_status'] = 'Official bounded evidence collected'


def spec27():
    by_property = defaultdict(list)
    for run in rows(NEON / 'results.tsv'):
        path = NEON / run['progress_tsv']
        if not path.is_file():
            continue
        for goal in final_rows(path):
            by_property[goal['property']].append((run, goal, path))
    return by_property


def chip_rows():
    manifest = REF / 'evidence/plena-chip-smt-d20/manifest_87.tsv'
    history = defaultdict(list)
    for event in rows(HISTORY):
        history[event['property']].append(event)
    old_costs = {entry['run']: entry for entry in rows(OLD / 'results.tsv')}
    production = {}
    batch = PROD / 'chip-production'
    for runtime in rows(batch / 'verified.tsv'):
        name = runtime['task']
        if name == 'plena_csr_reset_named':
            continue
        task_directory = batch / name
        [progress] = task_directory.glob('crisp-out/*/progress-*.tsv')
        for prop in final_rows(progress):
            production[prop['property']] = runtime, prop, progress
    local = spec27()
    for entry in rows(manifest):
        prop = entry['property']
        row = new_row('chip', prop, CHIP / entry['spec_file'], CHIP / entry['salt_file'],
                      'No explicit reset' if entry['reset_flag'] == 'NONE' else entry['reset_flag'] + ' high')
        row['next_action'] = 'Review local PDR with the backend pinned, and obtain a word-level bounded result with the same Crisp version while awaiting the fix'
        row['eta_utc'] = '11-22 first batch, 11-24 finish reruns, 11-26 close out'
        observations = sorted(history[prop], key=lambda item: int(item['depth']), reverse=True)
        historic = []
        for observation in observations:
            run = observation['crisp_run']
            historic.append(f"Crisp c82f61c depth {observation['depth']} {observation['crisp_group_verdict']}")
            if observation['crisp_group_verdict'] == 'refuted':
                wave = OLD / 'runs' / run / observation['crisp_detail']
                if wave.is_file():
                    historic.append(f'Older finite counterexample waveform {rel(wave)}, pending replay with the strict backend')
            if observation['crisp_group_verdict'] != 'passed' or row['evidence']:
                continue
            cost = old_costs[run]
            row.update(measurement(
                'pending', 'Crisp word-level BMC (historical)', observation['depth'], cost['wall_s'],
                cost['peak_rss_kib'], 'Historical wrapper-level total wall time and process-tree RSS', 'c82f61c', '6f7a08ca',
                'A historical bounded pass is available. Review the antecedent and bounded result with the official Crisp version', OLD / 'runs' / run / 'out', HISTORY))
        for solver in ('yices', 'bitwuzla'):
            legacy_result = entry[f'hist_{solver}_d20_verdict']
            if legacy_result:
                historic.append(f'Bare EBMC {solver} depth 20 {legacy_result}')
        if not row['evidence']:
            row['evidence'] = rel(HISTORY)
            row['detail'] = 'Official bounded result pending. This row records the historical runs'
        if any(event['crisp_group_verdict'] == 'refuted' for event in observations):
            row['next_action'] = 'Replay the older counterexample with the strict backend first, then decide whether to accept it and attach the waveform'
            row['eta_utc'] = '11-22 first batch'
        for run, outcome, path in local[prop]:
            if run['mode'] == 'whole_pdr':
                row['other_evidence'] = rel(path)
                if outcome['status'] == 'unknown':
                    historic.append('Official whole-design PDR ' + outcome['detail'])
            if run['mode'] in ('whole_pdr', 'veval_pdr') and outcome['status'] == 'proved':
                related = path.read_text()
                assert f'final\t{prop}\t' in related
                row.update(measurement(
                    'proved', 'EBMC new IC3/PDR' + (' · veval' if run['mode'] == 'veval_pdr' else ''),
                    '', run['wall_s'], run['peak_tree_kib'], 'Wrapper-level total wall time and process-tree RSS',
                    run['crisp_head'], run['ebmc_gitlink'], outcome['detail'], path, NEON / 'results.tsv'))
                row['next_action'], row['eta_utc'] = 'Retain the original wrapper, local proof point, and assumptions for verification', 'Evidence collected'
        if prop in production and row['verdict'] != 'proved':
            runtime, outcome, path = production[prop]
            v = outcome['status']
            if prop in RESET:
                assert v == 'vacuous'
                v = 'passed'
                depth = 10
                detail = 'Crisp BMC passed on the original model through d10. The single-cycle cold-start model raises rst only at #0, so rst ##1 rst never triggers'
                row.update(vacuous=NEVER_TRIGGERED, next_action='Retain the single-cycle cold-start model and original assertion', eta_utc='Bounded evidence collected')
            elif prop in LATE:
                assert v == 'vacuous'
                v = 'pending'
                hit, bound = LATE[prop]
                depth = 20
                row['historical_cover_sample'] = str(hit)
                row['vacuous'] = f'Not triggered within {depth} cycles'
                detail = f'depth 20 vacuous. The historical cover sampled the rewritten consequent at cycle {hit}, beyond the current bound'
                row['next_action'] = f'Retain the original SVA and reset, run BMC depth {bound} for this property alone, and check for an antecedent match'
                row['eta_utc'] = '11-22 to 11-24'
            elif v == 'passed':
                depth = 10
                row['vacuous'] = TRIGGERED
                detail = 'Crisp depth 10 reached the antecedent. Whole-design PDR currently does not support the corresponding conversion or transition constraints'
                row['next_action'], row['eta_utc'] = 'Replay the unbounded check on the pinned backend with Spec 39/43', '11-24 first review'
            else:
                assert v == 'unknown'
                historic.append('The official assertion-only depth 10 run passed. The antecedent was unchecked')
                v = 'pending'
                depth = 10
                detail = 'The original assertion passed at the bound. The official batch antecedent query timed out'
                row['next_action'], row['eta_utc'] = 'After collecting Spec 42 evidence, check the original antecedent individually or in a small batch', '11-22 to 11-24'
            row.update(measurement(v, 'Crisp word-level BMC/Yices', depth, runtime['wall_s'],
                                   round(float(runtime['peak_MiB']) * 1024), 'Official wrapper-level process-tree RSS',
                                   CRISP_48, FULL_EBMC, detail, path, path.parents[2] / 'cli.log'))
        elif row['verdict'] == 'pending':
            if prop.startswith('plena_isa_chip_vector_fp12.'):
                if not any(obs['depth'] == '20' and obs['crisp_group_verdict'] == 'passed' for obs in observations):
                    row['next_action'] = 'Obtain the official Crisp depth 10 result first, then increase the depth as the backend allows'
            elif prop == 'ext_20260801_spec.ext_r8_accept_atomic':
                row['next_action'] = 'Select only this property for official Crisp/Yices depth 20 and retain the original assumptions'
        if prop == INT_MEMORY:
            fresh = INT_MEMORY_PDR / 'stdout'
            if fresh.is_file() and 'sva_non_overlapped_implication not convertible' in fresh.read_text():
                historic.append('Crisp #54 / fd5ef342 unchanged PDR took 10.31 seconds and 1651512 KiB, exited 2, and did not support SVA conversion')
                row['alternative_evidence'] = rel(fresh)
                if row['verdict'] == 'pending':
                    row['next_action'] = 'Run unchanged word-level BMC first, then check whole-design unbounded safety after Spec 43 ships'
        row['historical'] = ' / '.join(historic)
        yield row


def chip_observations():
    for table in sorted(CHIP_REFRESH.glob('*/per_property_results.tsv')):
        for item in rows(table):
            journal = table.parent / item['progress_tsv']
            if journal.is_file():
                yield (
                    item['property'], item['timestamp_utc'],
                    measurement(item['status'], 'Crisp word-level BMC/Yices', item['depth'], item['wrapper_wall_s'],
                                item['wrapper_peak_tree_kib'], 'Official wrapper-level process-tree RSS',
                                item['crisp_head'], item['ebmc_gitlink'], item['detail'], journal,
                                table.parent / item['log_stdout']),
                )
    for table in sorted(CHIP_SPECIAL.glob('runs/*/try-*/result.tsv')):
        for item in rows(table):
            if not item['progress'] or not item['status']:
                continue
            yield (
                item['target'], item['ended_utc'],
                measurement(item['status'], 'Crisp word-level BMC/Yices', item['depth'], item['wall_seconds'],
                            round(float(item['peak_tree_MiB']) * 1024), 'Official single-target process-tree RSS',
                            item['crisp'], item['ebmc'], item['detail'], item['progress'], table.parent / 'stdout'),
            )


def apply_chip_observations(by_property, observed):
    for prop, _, result in observed:
        update = result.copy()
        row = by_property[prop]
        status, depth = update['verdict'], int(update['depth'])
        path = ROOT / update['evidence']
        finals = [r for r in final_rows(path) if r['property'] == prop]
        if not finals and status == 'unknown' and update['detail'].startswith('timeout after '):
            cli = ROOT / update['other_evidence']
            assert any(line.split(maxsplit=4)[:2] == [prop, status] and line.endswith(update['detail'])
                       for line in cli.read_text().splitlines()), (prop, cli)
            update['detail'] += ', CLI returned unknown and the incremental TSV has no final'
            row['alternative_evidence'] = rel(cli)
        else:
            assert any(r['status'] == status for r in finals), (prop, path)
        if status == 'passed':
            row['vacuous'] = TRIGGERED
        elif status == 'vacuous' and row['vacuous'] not in (TRIGGERED, NEVER_TRIGGERED):
            previous = re.match(r'Not triggered within (\d+) cycles', row['vacuous'])
            if previous is None or depth >= int(previous[1]):
                row['vacuous'] = f'Not triggered within {depth} cycles'
        if row['verdict'] in ('proved', 'refuted') or prop in RESET:
            continue
        if prop in LATE and depth < LATE[prop][1]:
            continue
        if status == 'passed':
            if row['verdict'] == 'passed' and depth < int(row['depth']):
                continue
            update['detail'] += '. Replay unbounded on the new backend. The original whole-design PDR rejected the constraints or SVA conversion'
            row.update(update)
            row['next_action'] = 'Retain the current bounded result and replay unbounded with the new backend'
            row['eta_utc'] = '11-22 first replay'
            continue
        if row['verdict'] != 'pending':
            continue
        update['verdict'] = 'pending'
        if status == 'vacuous':
            if prop in LATE:
                update['detail'] = f'Official depth {depth} remains vacuous. Explain the difference between the historical local cover and the whole-chip premise'
                row['next_action'] = 'Replay the original whole-chip antecedent and compare the constraints and sample order with the historical local cover'
                if prop == 'plena_isa_chip_fp_preserve.s_exp_fp__chip_other_register':
                    context = REF / 'spec44-preserve-witness-context.md'
                    if context.is_file():
                        update['detail'] += '. The historical local witness requires v_s_out_valid=1 in cycle 1. The whole-chip cold start allows only 0 at that cycle'
                        row['alternative_evidence'] = rel(context)
                        row['next_action'] = 'The original local witness has been ruled out. Continue checking bounds for the complete antecedent on the original chip'
            else:
                update['detail'] = f'Official depth {depth} is vacuous. Check why the antecedent did not trigger'
                row['next_action'] = 'Check the antecedent, reset, and earliest reachable time to account for the vacuous result'
                if prop == INT_MEMORY:
                    update['detail'] = f'Official depth {depth} is vacuous. The original store/load trigger sequence did not match within the bound'
                    row['next_action'] = 'Check the original antecedent at a deeper bound and replay unchanged whole-design PDR separately'
                elif prop.split('.', 1)[0] in INT_STARTUP_GROUPS:
                    update['detail'] = f'Official depth {depth} is vacuous. The original multicycle instruction antecedent did not match after cold start'
                    row['next_action'] = 'Check the earliest possible reachability bound for the original instruction sequence and query the complete antecedent alone'
        elif status == 'refuted':
            update['detail'] = 'The official counterexample awaits replay and waveform archiving. ' + update['detail']
            row['next_action'] = 'Verify the witness and archive its waveform'
        else:
            update['detail'] = 'The official follow-up check has no verdict yet. ' + update['detail']
            if prop == FLOAT_ZERO and 'vacuity check timed out' in update['detail']:
                row['next_action'] = 'Independently check cover at increasing bounds for the complete original antecedent and the complete original d20 assertion'
                row['work_status'] = 'Official d20 antecedent query timed out. Independent evidence collection is in progress'
            output = ROOT / update['other_evidence']
            stderr = output.with_name('stderr') if output.name == 'stdout' else output.with_suffix('.stderr')
            if stderr.is_file() and 'quantifiers are not allowed in logic QF_AUFBV' in stderr.read_text(errors='replace'):
                update['detail'] += '. Yices rejects quantifiers in QF_AUFBV'
                update['other_evidence'] = rel(stderr)
                row['next_action'] = 'Check EBMC\'s quantifier support path and rerun with pinned versions'
                if prop in VECTOR_LATE_QUANTIFIER:
                    update['detail'] += ', caused by the all-zero array_of.299 default for $past of a two-dimensional packed vector when history is too short'
        row.update(update)

def vector_crosscheck(by_property):
    start = VECTOR_BITWUZLA / 'assertion/start.tsv'
    if not start.is_file():
        return
    row = by_property[VECTOR_EXP]
    versions = VECTOR_BITWUZLA / 'VERSIONS.txt'
    row['alternative_evidence'] = rel(versions)
    result_table = VECTOR_BITWUZLA / 'outcomes.tsv'
    if not result_table.is_file():
        if row['verdict'] == 'pending':
            row['work_status'] = 'Bitwuzla running'
            row['next_action'] = 'Unchanged whole-chip fd5ef342/Bitwuzla depth 27 has started. Original assertion and antecedent evidence pending'
            row['eta_utc'] = '11-21 first original-assertion run before 19:56'
        return
    results = {r['phase']: r for r in rows(result_table)}
    assertion = results['assertion']
    row['alternative_evidence'] = rel(result_table)
    if row['verdict'] != 'pending':
        return
    antecedent = results.get('antecedent')
    verdict = assertion['result']
    row['historical'] += ' / bare EBMC fd5ef342/Bitwuzla depth 27 ' + verdict
    if 'PROVED up to bound 27' in verdict:
        row['next_action'] = 'Check antecedent reachability under the same configuration and record Crisp\'s current Yices limitation'
    elif 'REFUTED' in verdict:
        row['next_action'] = 'Replay the whole-chip antecedent and consequent, and verify the waveform and backend witness'
    elif verdict == 'timeout':
        row['work_status'] = 'First Bitwuzla run timed out'
        row['detail'] += f". The unchanged bare EBMC/Bitwuzla depth 27 run reached the limit after {assertion['wall_s']} seconds, with a process-tree peak of {assertion['peak_tree_kib']} KiB"
        row['next_action'] = 'Check reachability of the original antecedent on the same whole chip before scheduling a consequent rerun'
        row['eta_utc'] = '11-22 review bounds and solvers'
    else:
        row['next_action'] = 'Check where Bitwuzla stopped and review EBMC\'s quantifier diagnostic, then schedule a follow-up'
    if antecedent:
        row['historical'] += ' / same-bound antecedent cover ' + antecedent['result']

def priority_pdr_queue(by_property):
    path = PRIORITY_PDR / 'wrapper-queue.tsv'
    if not path.is_file():
        return
    for job in rows(path):
        for prop in job['properties'].split(','):
            row = by_property[prop]
            if row['verdict'] not in ('pending', 'passed'):
                continue
            if job['state'].startswith('running'):
                row['work_status'] = 'Whole-design PDR running'
                row['next_action'] += '. fd5ef342 whole-design PDR has started'
            elif job['state'].startswith('interrupted'):
                timeout_path = PRIORITY_PDR / 'runs/001-ext_20260801_spec/attempt-status.tsv'
                row['work_status'] = 'PDR released memory and awaits a rerun'
                row['next_action'] += '. Whole-design PDR stopped before shared memory reached the budget and awaits another attempt'
                if timeout_path.is_file():
                    row['alternative_evidence'] = rel(timeout_path)
            elif job['state'] == 'queued':
                row['next_action'] += '. fd5ef342 whole-design PDR is scheduled'
            if not row['alternative_evidence']:
                row['alternative_evidence'] = rel(path)

def prepared_vector_queue(by_property):
    if not VECTOR_QUEUE.is_file():
        return
    results = VECTOR_RUNS / 'results.tsv'
    completed = {item['property']: item for item in rows(results)} if results.is_file() else {}
    for entry in rows(VECTOR_QUEUE):
        row = by_property['plena_isa_chip_vector_fp12.' + entry['property']]
        if row['verdict'] != 'pending':
            continue
        result = completed.get(entry['property'])
        if result and result['status'] == 'vacuous (antecedent not reached)':
            run = VECTOR_RUNS / 'runs' / result['progress']
            journal, = run.glob('crisp-out/*/progress-*.tsv')
            assert any(item['property'] == row['property'] and item['status'] == 'vacuous'
                       for item in final_rows(journal)), journal
            row.update(measurement(
                'pending', 'Crisp word-level BMC/Yices', result['depth'], result['elapsed_s'], result['peak_rss_KiB'],
                'Single-property GNU time maximum RSS', '2a6f83ff6cec0a7c4ffede1c5eb208b6721961cd',
                '83e914af6d26da76b84559d1665cede1efc44e99',
                'Official depth 10 is vacuous. The original antecedent did not match within the bound. Verify the effective trigger bound and original-model evidence', journal, run / 'stdout',
            ))
            row['next_action'] = 'Check the effective window for the original antecedent. Await item 5 or a less expensive way to collect evidence'
            row['work_status'] = 'd10 vacuous. Complete antecedent evidence pending'
            row['alternative_evidence'] = rel(results)
            continue
        row['next_action'] = f"The unchanged single-property query at depth {entry['depth']} is ready once official PDR releases resources"
        row['eta_utc'] = '11-22 first round'
        if not row['alternative_evidence']:
            row['alternative_evidence'] = rel(VECTOR_QUEUE)


def record_r4_interrupt(by_property):
    attempts = R4_RUNS / 'attempts.tsv'
    if not attempts.is_file():
        return
    row = by_property[R4_PROP]
    if row['verdict'] != 'pending':
        return
    last = next((item for item in rows(attempts) if item['attempt'].startswith('010-')), None)
    if last and last['status'].startswith('OOM-killed solver'):
        row['detail'] += (
            f". In the original no-reset word-level d10 single-property run, the kernel OOM killer stopped Yices after {last['elapsed_s']} seconds. "
            f"systemd recorded a peak of {int(last['peak_cgroup_bytes']):,} bytes. The TSV has no final"
        )
        kernel_oom = R4_RUNS / ('attempt-' + last['attempt']) / 'kernel-oom.txt'
        if kernel_oom.is_file() and 'usage 23068672kB, limit 23068672kB' in kernel_oom.read_text():
            row['detail'] += '. The kernel log records that the scope reached the 22 GiB hard cap'
        row['next_action'] = 'Retain the historical candidate counterexample and await a more effective strict witness replay'
        row['work_status'] = 'The original-configuration rerun was interrupted. Evidence pending'
        row['alternative_evidence'] = rel(attempts)


def record_r4_vcd(by_property, choices):
    if choices.get('6') != 'a' or not R4_AUDIT.is_file() or not R4_SAMPLES.is_file():
        return
    assert any(f'`{R4_PROP.split(".", 1)[1]}`' in line and '\u6309\u539f\u6a21\u578b\u6536\u4e3a\u6709\u9650\u53cd\u4f8b' in line
               for line in SPEC44.read_text().splitlines())
    row = by_property[R4_PROP]
    assert row['reset'] == 'No explicit reset'
    assert not re.search(r'(?m)^\s*reset\s', (ROOT / row['salt']).read_text())
    old_run = OLD / 'runs/ext_20260801_spec.d10'
    old_salt = OLD / 'ext_20260801_spec.d10.salt'
    assert not re.search(r'(?m)^\s*reset\s', old_salt.read_text())
    log = old_run / 'out'
    refuted = re.search(rf'(?m)^\s+{re.escape(R4_PROP)}\s+refuted\s+(\d+\.\d+) s\s+(\S+\.vcd)$', log.read_text())
    assert refuted
    waveform = old_run / refuted[2]
    assert sha256(waveform.read_bytes()).hexdigest() == '89967f5e6e4a0a1877e3688ba3264aee4b51698e30fde8b558c72752c65afa21'
    samples = {entry['signal']: (entry['step0'], entry['step1']) for entry in rows(R4_SAMPLES)}
    assert samples['rst'] == ('0', '0') and samples['issued_c_valid'] == ('0', '1')
    assert samples['issued_c_op'][1] == '0x2e' and samples['u_dut.decoder_init.decode_dispatch_fire'][1] == '1'
    assert samples['u_dut.decoder_init.active_decode_instruction_type'][1] == '0x5'
    assert samples['u_dut.decoder_init.stall_for_read_rd'][1] == '0'
    assumptions = re.findall(r'\b(\w+)\s*:\s*assume\s+property', (ROOT / row['source']).read_text())
    assert assumptions == ['ext_r8_no_unsolicited_first']
    attempt, = (item for item in rows(R4_RUNS / 'attempts.tsv') if item['attempt'].startswith('010-'))
    assert attempt['status'].startswith('OOM-killed solver')
    strict_progress, = (R4_RUNS / ('attempt-' + attempt['attempt'])).glob('crisp-out/*/progress-*.tsv')
    assert not list(final_rows(strict_progress))
    detail = (
        'Record a finite counterexample under Spec 44 item 6a using the historical whole-chip VCD from Crisp c82f61c on the original model with arbitrary initial state and no explicit reset. '
        'rst is 0 in both samples. The sole original assumption $rose(rst) |=> !instr_mem_tl_d_valid_i holds. '
        'In step1, issued_c_valid=1 and issued_c_op=0x2e, matching the original prohibited-issue condition. '
        f"The strict replay of the original configuration on the current version was OOM-killed after {attempt['elapsed_s']} seconds. "
        f"The recorded peak was {int(attempt['peak_cgroup_bytes']):,} B. There was no final, and strict infinite extension was not established. "
    )
    row.update(measurement('refuted', 'Crisp c82f61c · historical whole-chip word-level BMC waveform', 10, refuted[1], '',
                           '', 'c82f61c', '', detail, log, strict_progress))
    row.update(historical_cover_sample='1', waveform=rel(waveform), alternative_evidence=rel(R4_AUDIT),
               work_status='Recorded under the original model with no explicit reset', eta_utc='Settled', next_action='Retain the historical finite counterexample and the strict replay OOM record')


def record_spec43_trial(by_property):
    if not SPEC43_TRIAL.is_file():
        return
    trial = {r['field']: r['value'] for r in rows(SPEC43_TRIAL)}
    assert trial['ic3'] == 'property check entered' and trial['oom_kill'] == '0'
    row = by_property[INT_MEMORY]
    note = (
        f"Unchanged PDR with EBMC Spec 43 candidate {trial['run_revision'][:8]} reached new IC3. "
        f"With a {trial['timeout_s']}-second limit, the run took {trial['wall_s']} seconds and peaked at {trial['max_rss_kib']} KiB RSS. "
        f"Exit {trial['rc']}. No OOM or property verdict"
    )
    row['historical'] += ' / ' + note
    if row['verdict'] in ('pending', 'passed'):
        row['detail'] += '. ' + note
        row['next_action'] = 'Review the official PDR result and query the original antecedent alone at a deeper bound'
        row['alternative_evidence'] = rel(SPEC43_TRIAL)
        if (INT_MEMORY_OFFICIAL / 'start-utc.txt').is_file() and not (INT_MEMORY_OFFICIAL / 'returncode.txt').is_file():
            row['work_status'] = 'Official whole-design PDR running'

def official_int_memory():
    end = INT_MEMORY_OFFICIAL / 'returncode.txt'
    if not end.is_file():
        return None
    journals = list(INT_MEMORY_OFFICIAL.glob('crisp-out/*/progress-*.tsv'))
    if len(journals) != 1:
        return None
    [journal] = journals
    outcomes = [row for row in final_rows(journal) if row['property'] == INT_MEMORY]
    totals = (INT_MEMORY_OFFICIAL / 'time.txt').read_text().splitlines()
    if not totals or len(totals[-1].split()) != 3:
        return None
    wall, peak, _ = totals[-1].split()
    cli = INT_MEMORY_OFFICIAL / 'stdout'
    target = re.escape(INT_MEMORY)
    reported = re.search(rf'^ +{target} +(\w+) +(\d+\.\d+) s(?: +(.*))?$', cli.read_text(), re.M)
    if reported:
        wall = reported[2]
    status = outcomes[0]['status'] if outcomes else 'No verdict'
    detail = outcomes[0]['detail'] if outcomes else 'No final in the incremental TSV'
    if not outcomes and reported:
        status = f'CLI {reported[1]}'
        detail = f'{reported[3] or ""}, no final in the incremental TSV'
    memory_after = INT_MEMORY_OFFICIAL / 'memory-events-after.txt'
    if memory_after.is_file() and re.search(r'^oom_kill 0$', memory_after.read_text(), re.M):
        detail += ', no OOM kill'
    return dict(verdict=status, detail=detail, wall=wall, peak=peak,
                exit=end.read_text().strip(), journal=journal, cli=cli)

def record_official_int_memory(by_property, replay):
    if replay is None:
        return
    row = by_property[INT_MEMORY]
    note = (
        f"Official Crisp #55 / 83e914af whole-design PDR reported {replay['verdict']} after {replay['wall']} seconds, "
        f"with peak RSS {replay['peak']} KiB and exit {replay['exit']}. {replay['detail']}"
    )
    row['historical'] += ' / ' + note
    if replay['verdict'] == 'proved' and replay['exit'] == '0':
        row.update(measurement(
            'proved', 'Crisp / EBMC new IC3/PDR', '', replay['wall'], replay['peak'],
            'Official whole-design PDR GNU time peak RSS', '2a6f83ff6cec0a7c4ffede1c5eb208b6721961cd',
            '83e914af6d26da76b84559d1665cede1efc44e99', replay['detail'],
            replay['journal'], INT_MEMORY_OFFICIAL / 'command.txt'))
        row['next_action'], row['eta_utc'] = 'Retain the official unchanged unbounded proof evidence', 'Evidence collected'
        row['work_status'] = 'Evidence collected'
    elif row['verdict'] in ('pending', 'passed'):
        row['detail'] += '. ' + note
        row['work_status'] = 'Official PDR finished and awaits disposition'
        row['next_action'] = 'Review the official PDR diagnostic and schedule a follow-up on the original property as deeper cover progresses'
    row['alternative_evidence'] = rel(replay['journal'] if replay['verdict'] == 'proved' else replay['cli'])


def int_cover_timeouts():
    if not INT_COVER_QUEUE.is_file():
        return {}
    completed = {}
    for item in rows(INT_COVER_QUEUE):
        if item['case'] == 'common':
            continue
        runs = INT_COVER_QUEUE.parent / 'runs' / item['case']
        latest = max(runs.glob('try-*/result.tsv'), default=None)
        if latest is None:
            continue
        result = next(rows(latest))
        assert (result['cover'], result['depth']) == (item['cover'], item['depth']), latest
        if result['stopped'] == 'cover timeout':
            completed[item['assertion']] = (result, latest)
    return completed


def record_int_windows(by_property, common_cover, cover_timeouts):
    if not INT_WINDOWS.is_file():
        return
    for item in rows(INT_WINDOWS):
        row = by_property[item['assertion']]
        if row['verdict'] != 'pending' or row['depth'] != '20' or 'vacuous' not in row['detail']:
            continue
        start = item['min_post_reset_pass']
        last = item['max_pass_d20_antecedent']
        lower = item['first_possible_new_pass_lower_bound']
        match = item['first_possible_match_lower_bound']
        row['detail'] += f'. Depth 20 requires the first PASS_ADDR at #{start}–{last}. The conservative lower bound in the original RTL is #{lower}, and the complete antecedent matches no earlier than #{match}'
        if common_cover:
            row['detail'] += '. The common-prefix d44 query timed out. Reachability evidence at a deeper bound is still pending'
        if row['property'] != INT_MEMORY:
            row['next_action'] = 'Queue a d48 query for the complete original antecedent alone and retain the explanation for d20 vacuity'
            row['alternative_evidence'] = rel(INT_WINDOWS_REPORT)
            row['work_status'] = 'Bounded vacuity explained. A deeper check is scheduled'
        if row['property'] in cover_timeouts:
            result, evidence = cover_timeouts[row['property']]
            row['detail'] += (
                f". The complete antecedent query at d{result['depth']} timed out after {result['wall_seconds']} seconds, "
                f"with a process-tree peak of {result['peak_tree_MiB']} MiB and no SAT or UNSAT result"
            )
            row['next_action'] = 'Collect the remaining deeper-bound results and schedule follow-up evidence collection under the same original configuration'
            row['work_status'] = 'd20 vacuity explained. The complete antecedent query at the deeper bound timed out'
            if row['property'] != INT_MEMORY:
                row['alternative_evidence'] = rel(evidence)
    if INT_COVER_PAUSE.is_file():
        planned = {item['case']: item['assertion'] for item in rows(INT_COVER_QUEUE)}
        for item in rows(INT_COVER_PAUSE):
            row = by_property[planned[item['case']]]
            if row['verdict'] != 'pending':
                continue
            in_flight = item['state'] == 'existing attempt preserved'
            row['detail'] += ('. d48 was paused. The query had just started and issued no verdict' if in_flight else
                              '. The d48 antecedent query was paused before it started')
            row['next_action'] = 'Await item 5 or a more effective query on the same model'
            row['eta_utc'] = 'Paused'
            row['work_status'] = 'Deeper-bound antecedent query paused'
            if row['property'] != INT_MEMORY:
                row['alternative_evidence'] = rel(INT_COVER_PAUSE)
    if INT_G2_WINDOWS.is_file():
        for item in rows(INT_G2_WINDOWS):
            row = by_property[item['assertion']]
            if row['verdict'] != 'pending' or row['depth'] != '20' or 'vacuous' not in row['detail']:
                continue
            start = item['first_pass_min']
            last = item['d20_first_pass_max']
            match = item['first_antecedent_lower_bound']
            row['detail'] += f'. The first PASS_ADDR must be at #{start}–{last}. The original RTL has a conservative lower bound of #33, and the complete antecedent matches no earlier than #{match}'
            row['next_action'] = (
                'Use the six d48 queries as a reference, then query the complete antecedent for this operation and index alone'
                if common_cover else 'Collect common d44 evidence before querying the complete antecedent for this operation and index alone'
            )
            row['alternative_evidence'] = rel(INT_G2_REPORT)
            row['work_status'] = 'Bounded vacuity explained. A deeper check awaits scheduling'
    if SCALAR_WINDOWS.is_file():
        for item in rows(SCALAR_WINDOWS):
            row = by_property[item['property']]
            if row['verdict'] != 'pending' or row['depth'] != '20' or 'vacuous' not in row['detail']:
                continue
            first = item['first_possible_readback_during_d20']
            bound = item['rtl_readback_lower_bound']
            row['detail'] += f'. The antecedent\'s final cycle requires a PASS_ADDR readback. Depth 20 requires #{first}–20, and the original wiring gives a conservative lower bound of #{bound}'
            row['next_action'] = 'Schedule cover for the complete antecedent and the two cycles after readback based on the actual startup window'
            row['alternative_evidence'] = rel(SCALAR_WINDOWS)
            row['work_status'] = 'Bounded vacuity explained. A deeper check awaits scheduling'

def record_fp_windows(by_property):
    if not FP_WINDOWS.is_file():
        return
    for item in rows(FP_WINDOWS):
        row = by_property[item['property']]
        if row['verdict'] != 'pending' or 'vacuous' not in row['detail']:
            continue
        end, consequent = int(item['antecedent_end_min']), int(item['consequent_min'])
        if end > 20:
            row['detail'] += f'. The shortest antecedent of the source property ends at cycle {end}, and the consequent is at cycle {consequent}. Both exceed depth 20'
            row['work_status'] = 'd20 vacuity explained by the property length. Deeper-bound evidence is pending'
        elif row['depth'] == '20':
            row['detail'] += (
                f". The syntax allows the first execution-stage LD_OUT at #{item['first_ld_out_min']}–{item['ld_out_max_d20']}. "
                'A conservative bound puts opcodes from new fetches no earlier than #37. Check old execution-stage values and recovery from stalls on the original model'
            )
            row['work_status'] = 'd20 vacuous. The whole-chip path explanation remains to be proved'
            row['next_action'] = 'Keep the execution-stage reset and stall recovery, and obtain whole-chip evidence for the complete original antecedent'
        if not row['alternative_evidence']:
            row['alternative_evidence'] = rel(FP_WINDOWS_REPORT)

def record_kinds_handoff(by_property):
    if not KINDS_ACTIVE.is_dir():
        return
    audit = KINDS_TAIL / 'SUMMARY.txt'
    assertions = KINDS_TAIL / 'orig_d20.stdout.tail.txt'
    cover = KINDS_TAIL / 'cov_d1.stdout.tail.txt'
    for prop in KINDS_RESET_CASES:
        row = by_property[prop]
        if row['verdict'] != 'pending':
            continue
        row['next_action'] = 'Move to the end of the whole-chip BMC queue and review the rst antecedent alone on the original model'
        row['eta_utc'] = 'After the other five wrappers finish'
        row['work_status'] = 'Deferred. Retain the original antecedent solver evidence'
        if KINDS_INTERRUPTED.is_file():
            row['detail'] += '. This d20 antecedent query was manually interrupted. The incremental TSV has no final verdict'
            row['alternative_evidence'] = rel(KINDS_INTERRUPTED)
        if all(path.is_file() for path in (audit, assertions, cover)):
            assert any(line.startswith(f'[{prop}]') and line.endswith('PROVED up to bound 20')
                       for line in assertions.read_text().splitlines()), prop
            row.update(measurement(
                'pending', 'EBMC word-level BMC/Yices · independent original assertion', 20, 48.73, 4131240,
                'Two-target BMC, GNU time maximum RSS', '', 'fe6f8ac1fde706dd0b404f875e9d8ec6cb976ec7',
                'No counterexample to the original assertion at depth 20. The original-model d1 waveform confirms rst=1 at cycle 0 and both valid signals at 0 in cycle 1. '
                'A nonvacuous verdict still requires evidence that the same prefix extends to cycle 20', assertions, cover,
            ))
            row['alternative_evidence'] = rel(audit)
            row['next_action'] = 'Check extension of the cycle 0 rst prefix through depth 20 under the original configuration with no explicit reset'
            row['work_status'] = 'Original assertion passed at d20. Antecedent witness at the same bound pending'
            row['eta_utc'] = 'After the last queued run releases resources, first run limited to 300 seconds'
            if (KINDS_TAIL / 'cov_d20.time').is_file() and 'result=TIMEOUT_300s' in audit.read_text():
                row['detail'] += '. The fixed-point d20 Yices query timed out at 300.45 seconds with a peak of 4,128,200 KiB'
                row['next_action'] = 'Continue the fixed-point d20 witness query on the same model with word-level Z3'


def record_short_tail_witnesses(by_property):
    cases = (
        (SCALAR_STARTUP + '.gp0__chip_zero', 'scalar_gp0', 'the antecedent matches at cycle 1 and the consequent is checked at cycle 3'),
        (FLOAT_ZERO, 'fp_fp0', 'the antecedent matches at cycles 3–4 and the consequent is checked at cycle 5'),
    )
    for prop, case, matching in cases:
        bundle = TAIL_EVIDENCE / case
        audit, assertions = bundle / 'SUMMARY.txt', bundle / 'orig_d20.stdout.tail.txt'
        row = by_property[prop]
        if row['verdict'] != 'pending' or not audit.is_file() or not assertions.is_file():
            continue
        assert any(line.startswith(f'[{prop}]') and line.endswith('PROVED up to bound 20')
                   for line in assertions.read_text().splitlines()), prop
        row['detail'] += f'. An independent EBMC query found no counterexample to the original assertion at d20. In the d5 waveform for the complete original antecedent, {matching}. A d20 witness on the same model is pending'
        row['alternative_evidence'] = rel(audit)
        row['next_action'] = 'Retain the original cold-start reset and use word-level Z3 to extend the matched original antecedent through cycle 20'
        row['work_status'] = 'Original assertion passed at d20. Antecedent witness at the same bound pending'
        row['eta_utc'] = 'After the last queued run releases resources, first run limited to 300 seconds'

    atomic = by_property['ext_20260801_spec.ext_r8_accept_atomic']
    if atomic['verdict'] == 'pending' and 'vacuity check timed out' in atomic['detail']:
        atomic['next_action'] = 'With no explicit reset and the original timing assumption, query the A-channel handshake antecedent alone at d20'


def record_tail_closeout(by_property):
    if not TAIL_CONSOLIDATION.is_file():
        return
    outcomes = {
        '#12_kinds_l1_rem2': 'The d20 Yices, fixed-input replay, Z3, and Bitwuzla queries all timed out. The AIG hit the 16 GiB cap',
        '#11_scalar_gp0': 'The fixed-point d20 Z3 query on the original antecedent timed out at 300.65 seconds',
        '#10_fp_fp0': 'The fixed-point d20 Z3 query on the original antecedent timed out at 300.65 seconds',
        '#01_ext_r8_atomic': 'The original assertion with its timing assumption had no counterexample at d20. The Z3 handshake antecedent query at the same bound hit the 20 GiB cap at 122.02 seconds',
    }
    for item in rows(TAIL_CONSOLIDATION):
        group = item['group_slot']
        if group not in outcomes:
            continue
        assert item['standalone_orig_d20_yices'].startswith('PROVED_up_to_bound_20'), item
        for prop in item['properties'].split(','):
            row = by_property[prop]
            if row['verdict'] != 'pending':
                continue
            row['detail'] += '. ' + outcomes[group]
            row['alternative_evidence'] = rel(item['summary_path'])
            row['work_status'] = 'Original assertion passed at d20. Antecedent witness at the same bound pending'
            row['next_action'] = 'Retain antecedent evidence and await a new evidence path on the same model'
            row['eta_utc'] = 'Awaiting the next approach'
            if prop == 'plena_kinds_chip_l1_spec.pm_prefetch_valid_reset':
                row['next_action'] = 'Use #55 for a short PDR review at the original veval proof point'
                row['eta_utc'] = '11-22 overnight short run, limited to 120 seconds'


def record_pm_pdr_trial(by_property):
    summary = PM_PDR_TRIAL / 'VERSIONS_AND_RESULT.txt'
    if not summary.is_file():
        return
    row = by_property['plena_kinds_chip_l1_spec.pm_prefetch_valid_reset']
    if row['verdict'] != 'pending':
        return
    journal, = PM_PDR_TRIAL.glob('progress/progress-*.tsv')
    final, = final_rows(journal)
    assert (final['property'], final['status']) == (row['property'], 'unknown'), final
    assert 'exhausted available memory' in final['detail'], final
    result = dict(line.split('=', 1) for line in summary.read_text().splitlines() if '=' in line)
    row['detail'] += (
        f". #55 veval PDR targeted the entire u_dut and hit the 8 GiB memory limit after {result['wall_s']} seconds, "
        f"with a cgroup peak of {result['cgroup_memory_peak_mib']} MiB and final unknown"
    )
    row['next_action'] = 'Prioritize the smaller reset path and retain the original u_dut trial evidence'
    row['eta_utc'] = 'Independent review pending'
    if PM_CONE_REPORT.is_file():
        if (PM_CONE_ARCHIVE / 'VERSIONS.txt').is_file():
            row['detail'] += '. The hand-projected cone PDR and independent wiring review lift unbounded safety. Infinite extension of the whole-chip trigger remains to be proved'
            row['work_status'] = 'Whole-chip unbounded safety proved. Infinite extension of the antecedent pending'
            row['next_action'] = 'Check totality of the original model or a trigger witness that can be extended'
            row['eta_utc'] = 'Independent extension evidence pending'
        else:
            row['detail'] += '. PDR proved the reset path with the original components and wiring. Check whether it lifts to the original whole-chip property'
        row['alternative_evidence'] = rel(PM_CONE_REPORT)
    else:
        row['alternative_evidence'] = rel(summary)

def record_split_handoffs(by_property, observed):
    if not KINDS_INTERRUPTED.is_file():
        return
    refreshed = {prop for prop, _, result in observed if CHIP_REFRESH in (ROOT / result['evidence']).parents}
    for attempt in rows(KINDS_INTERRUPTED):
        wrapper = attempt['wrapper']
        if wrapper not in (SCALAR_STARTUP, FLOAT_BATCH) or attempt['status'] != 'interrupted':
            continue
        patterns = [p.strip() for p in attempt['properties'].split(',')]
        for prop, row in by_property.items():
            if not any(fnmatchcase(prop, pattern) for pattern in patterns):
                continue
            if row['verdict'] != 'pending' or prop in refreshed:
                continue
            row['work_status'] = 'The original wrapper run was interrupted and awaits split reruns'
            row['alternative_evidence'] = rel(KINDS_INTERRUPTED)
            if wrapper == FLOAT_BATCH:
                row['detail'] += '. The original ten-target d20 run was manually stopped during main assertion batch B221, before antecedent checks. The incremental TSV has no final'
                row['eta_utc'] = 'Schedule FP after the seven scalar properties finish'
                if prop == FLOAT_MAP:
                    row['next_action'] = 'Select the original s_map_v_fp alone, move it to the end of the queue, and limit the first run to 1,800 seconds'
                elif prop == FLOAT_ZERO:
                    row['next_action'] = 'Select the original fp0 alone. If the antecedent query stalls, obtain complete antecedent and original assertion evidence independently'
                else:
                    row['next_action'] = 'Independently replay at depth 20 with the original wrapper\'s eight long-antecedent properties'
            else:
                row['detail'] += '. The original eight-target d20 query was stopped manually on the gp0 antecedent. No final was published'
                row['eta_utc'] = 'Use the split queue'
                if prop.endswith('.gp0__chip_zero'):
                    row['next_action'] = 'Select gp0 alone under the original whole-chip conditions and obtain complete antecedent and original assertion evidence independently'
                else:
                    row['next_action'] = 'Prioritize the other seven properties individually in the original wrapper and replay official d20'


def other_results(by_property):
    updated = VERIFIED_OUTCOMES
    if not updated.is_file():
        if ARGS and ARGS.verified_outcomes:
            raise ValueError(f'{updated}: expected an approved outcomes TSV')
        return
    for number, update in enumerate(rows(updated), 2):
        property_name = update['property']
        row = by_property[property_name]
        status = update['verdict']
        if status not in ('proved', 'passed', 'refuted'):
            raise ValueError(f'{updated}:{number}: invalid ledger verdict {status!r}')
        if {update['verdict'], row['verdict']} == {'proved', 'refuted'}:
            raise ValueError(f"Conflicting proof and counterexample for {property_name}")
        if 'vacuous' in update:
            context = f'{updated}:{number}: {property_name}'
            validate_vacuity(update['vacuous'], context)
            update['vacuous'] = row['vacuous'] = merge_vacuity(row['vacuous'], update['vacuous'], context)
        if RANK[status] < RANK[row['verdict']]:
            continue
        if update['verdict'] == row['verdict'] == 'passed' and int(update['depth']) < int(row['depth']):
            continue
        assert update['engine'] and update['wall_s'] and update['peak_kib'], update
        assert all((ROOT / update[key]).is_file() for key in ('evidence', 'other_evidence') if update[key]), update
        if update['verdict'] == 'refuted':
            assert update['waveform'] and (ROOT / update['waveform']).is_file(), update
        row.update((key, value) for key, value in update.items() if key in row and key != 'property')
        if row['verdict'] == 'proved':
            row['work_status'] = 'Whole-chip unbounded proof complete'
        if row['verdict'] in ('proved', 'refuted'):
            row['next_action'], row['eta_utc'] = 'Retain the result and rerun command', 'Evidence collected'


def record_spec27_lift_review(by_property):
    if not SPEC27_LIFT_REVIEW.is_file():
        return
    for audit in rows(SPEC27_LIFT_REVIEW):
        row = by_property[audit['property']]
        assert row['verdict'] == 'proved' and row['crisp_sha'] == CRISP_40, row
        assert any(item['property'] == row['property'] and item['status'] == 'proved'
                   for item in final_rows(ROOT / row['evidence'])), row
        row['detail'] += '. Independent wiring review confirms the unbounded safety result lifts to the whole chip'
        row['alternative_evidence'] = rel(SPEC27_LIFT_REPORT)
        if audit['witness_state'] == '\u65e0\u9700\u89c1\u8bc1':
            row['detail'] += ', the original property has no antecedent'
            continue
        row['verdict'] = 'pending'
        row['detail'] += f". Infinite extension of the original whole-chip antecedent {audit['original_premise']} remains to be proved"
        row['next_action'] = audit['next_action']
        row['work_status'] = 'Whole-chip unbounded safety proved. Infinite extension of the antecedent pending'


def apply_project_decisions(by_property):
    choices = {row['item']: row['choice'] for row in rows(PROJECT_DECISIONS)} if PROJECT_DECISIONS.is_file() else {}
    if choices.get('4') == 'a':
        for prop in RESET:
            row = by_property[prop]
            assert row['verdict'] == 'passed', row
            row['detail'] += '. Covers the original single-cycle cold start only. A separate control checks stability under a two-cycle hold'
            row['next_action'] = 'Retain the original property and cold-start configuration. Neon will run a separate two-cycle reset control'
            row['eta_utc'] = 'Settled'
            row['work_status'] = 'Original-model bounded evidence collected'
            row['alternative_evidence'] = rel(PROJECT_DECISIONS)
    if choices.get('5') == 'b':
        for row in by_property.values():
            if row['scope'] != 'chip' or row['verdict'] != 'pending':
                continue
            if row['work_status'] == 'Whole-chip unbounded safety proved. Infinite extension of the antecedent pending':
                continue
            if row['property'] == 'ext_20260801_spec.ext_r4_mask_op_not_issued':
                row['next_action'] = 'Check which local proof points can lift. Validate older candidate counterexamples on the original model'
                continue
            row['next_action'] = 'Check local proof points and interface premises under Spec 27, then schedule liftable unbounded proofs'
        if LOCAL_PDR_QUEUE.is_file():
            for item in rows(LOCAL_PDR_QUEUE):
                row = by_property[item['property']]
                if row['verdict'] != 'pending':
                    continue
                readiness = 'Assigned' if item['state'] == '\u6d3e\u53d1' else 'After reviewing the first property'
                row['next_action'] = (
                    f"{readiness}. Check veval wiring and premises. This PDR round has a {item['timeout_s']}-second, {item['memory_gib']} GiB limit"
                )
    return choices


def record_reset_contrast(by_property):
    summary = CSR_RESET_CONTRAST / 'VERSIONS_AND_RESULT.txt'
    if not summary.is_file():
        return
    journal, = CSR_RESET_CONTRAST.glob('progress/progress-*.tsv')
    outcomes = {event['property']: (event['status'], event['detail']) for event in final_rows(journal)}
    assert set(outcomes) == RESET and set(outcomes.values()) == {('passed', 'bmc depth 4')}, journal
    for prop in RESET:
        row = by_property[prop]
        row['detail'] += '. The independent two-cycle reset control passed at d4, with the antecedent at cycles 0–1 and the consequent at cycle 2'
        row['next_action'] = 'Retain the original single-cycle result and independent two-cycle control'
        row['alternative_evidence'] = rel(journal)


def record_approved_bookings(by_property):
    decision7 = {row['property']: row for row in rows(DECISION7_BATCH)}
    decision8 = {row['property']: row for row in rows(DECISION8_BATCH)}
    fp_prefixes = (FLOAT_BATCH + '.', 'plena_isa_chip_fp_preserve.')
    assert len(decision7) == 26 and not decision7.keys() & decision8.keys()
    assert len(decision8) == 18 and decision8.keys() == {
        prop for prop in by_property if prop.startswith(fp_prefixes) and prop != FLOAT_ZERO
    }
    ext_atomic = 'ext_20260801_spec.ext_r8_accept_atomic'
    assert {FLOAT_ZERO, ext_atomic} <= decision7.keys()

    for prop, result in decision7.items():
        row = by_property[prop]
        assert result['verdict'] == 'proved' and not result['depth'] and row['verdict'] != 'refuted', result
        assert all(result[key] and (ROOT / result[key]).is_file()
                   for key in ('evidence', 'other_evidence', 'waveform')), result
        prior_detail = row['detail']
        if prop in (FLOAT_ZERO, ext_atomic) and row['verdict'] == 'passed':
            row['alternative_evidence'] = row['evidence']
        row.update((key, value) for key, value in result.items() if key in row and key != 'property')
        detail = result['detail'].replace('\u524d\u4ef6\u4e3a\u6709\u9650\u89c1\u8bc1\uff0c\u4e25\u683c\u65e0\u9650\u5ef6\u62d3\u8bc1\u4e66\u672a\u53d6\u5f97\u3002', '').replace(
            '\u4e24\u6001\u96f6\u521d\u503c\u6574\u7247\u4eff\u771f\u5168\u72b6\u6001 lasso\uff0c\u539f\u751f\u4e25\u683c\u65e0\u9650\u5ef6\u62d3\u8bc1\u4e66\u672a\u53d6\u5f97\u3002', ''
        ).replace('\u9700 Leiqi \u5355\u72ec\u786e\u8ba4\uff08\u539f assume\u3001\u65e0\u663e\u5f0f\u590d\u4f4d\uff09\u3002', '')
        if prop == ext_atomic:
            detail += 'The original configuration has no explicit reset, and the sole original assume holds in the witness. '
        elif prop == FLOAT_ZERO:
            _, separator, note = prior_detail.partition('veval 11-15 ')
            assert separator, prop
            note = note.split('\u3002' + LEGACY_DECISION7_NOTE, 1)[0]
            note = note.split('. ' + DECISION7_NOTE, 1)[0].replace('\u4e0e\u672c\u8868 d5', '\u4e0e\u672c\u8868\u6b64\u524d d5')
            detail += 'veval 11-15 ' + note.rstrip('. \u3002') + '. '
        elif prop == SCALAR_STARTUP + '.c_loop_end__chip_result':
            v2 = ROOT / 'experiment/crisp-engineer-opus2-high/loop-end-skid/V2_loopstart/replay.vcd'
            assert v2.is_file(), v2
            row['waveform'] = rel(v2)
            detail += 'V2 with the paired LOOP_START matched at #65–#68 via the skid path. The actual and reference values at #70 are both 0. '
        row.update(detail=detail.rstrip() + ' ' + DECISION7_NOTE + '.', vacuous=TRIGGERED,
                   work_status=DECISION7_NOTE, next_action='Retain the lifting review and original-chip evidence', eta_utc='Settled')

    for prop, result in decision8.items():
        row = by_property[prop]
        depth = result['depth']
        assert result['verdict'] == 'vacuous' and depth.isdecimal(), result
        outcome, = (item for item in final_rows(ROOT / result['evidence']) if item['property'] == prop)
        assert (outcome['status'], outcome['detail']) == (
            'vacuous', f'antecedent not reached within depth {depth}',
        ), outcome
        if row['verdict'] in ('proved', 'refuted') or (row['verdict'] == 'passed' and int(row['depth']) > int(depth)):
            continue
        vacuous = row.get('vacuous')
        row.update((key, value) for key, value in result.items() if key in row and key != 'property')
        row.update(verdict='passed', vacuous=TRIGGERED if vacuous == TRIGGERED else f'Not triggered within {depth} cycles',
                   detail=f'The original-model BMC has no counterexample within {depth} cycles. Item 8 approved (11-23). ',
                   alternative_evidence='', work_status='Original-model bounded evidence collected',
                   next_action='Obtain an original-model unbounded proof or counterexample', eta_utc='Bounded evidence collected')

    cases = {row['property']: row for row in rows(CSR_STABLE_KIND)}
    assert cases.keys() == RESET, CSR_STABLE_KIND
    for prop, result in cases.items():
        row = by_property[prop]
        prior_bmc = Path(result['previous_evidence'])
        assert (result['engine'], result['max_k'], result['unbounded_safety'], result['crisp_final'], result['detail']) == (
            'kind', '4', 'proved', 'vacuous', 'antecedent proved unreachable',
        ), result
        outcome, = (item for item in final_rows(prior_bmc) if item['property'] == prop)
        assert (outcome['status'], outcome['detail']) == (
            'vacuous', 'antecedent not reached within depth 10',
        ), outcome
        row.update(measurement(
            'proved', 'Crisp / EBMC whole-design word-level k-induction · Yices', '', result['wall_s'],
            int(result['peak_bytes']) // 1024, 'cgroup peak for the run shared by all three properties',
            '071da178d35f464bfbdef434fbc728705a4eb275', 'ce671bf63ade068f5e7e97da9cd72e906ac5fe85',
            'Original-model word kind k=4 proved unbounded safety. The auxiliary kind query proved the antecedent unreachable', CSR_STABLE_KIND, prior_bmc,
        ))
        row.update(vacuous=NEVER_TRIGGERED, work_status='Whole-design unbounded proof complete', eta_utc='Settled')
    record_reset_contrast(by_property)


def record_retained_triggers(by_property):
    # Apart from CSR, these are the pre-booking proofs with certified original-chip antecedents.
    prefixes = (CSR_RESET_NO, CSR_SET)
    original_triggers = {
        'ext_20260801_spec.ext_r8_ready_when_requesting',
        'plena_kinds_chip_l1_spec.pv_ele_a_reset',
        'plena_kinds_chip_l1_spec.pm_scale_d_ready_reset',
        'plena_kinds_chip_l1_spec.pv_prefetch_valid_reset',
        'plena_kinds_chip_l1_spec.pm_prefetch_valid_reset',
        'plena_kinds_chip_l1_spec.pwrite_ready_scale',
    }
    for prop, row in by_property.items():
        if row['verdict'] == 'refuted' or (row['verdict'] == 'proved'
                                          and (prop.startswith(prefixes) or prop in original_triggers)):
            row['vacuous'] = TRIGGERED
        else:
            row.setdefault('vacuous', UNCHECKED)


def record_csr_kind(by_property):
    verification = (CSR_KIND_RUN / 'verification.log').read_text()
    versions = dict(re.findall(r'(?m)^(Crisp|hw-cbmc) ([0-9a-f]{40})$', verification))
    batches = (
        (CSR_RESET_NO, 11, 'reset-kind-k2', '2', 'proved; vacuity check: out of memory',
         'Whole-design k-induction k=2 proved unbounded safety. This vacuity check ran out of memory. The evidence of nonvacuity is a d10 antecedent match with the same RTL and .salt (rst is a top-level input)'),
        (CSR_SET, 10, 'csr-kind-k4', '4', 'proved; vacuity check timed out',
         'Whole-design k-induction k=4 proved unbounded safety. This vacuity check timed out. The evidence of nonvacuity is a d10 run with the same RTL and .salt that returned passed (nonvacuous)'),
    )
    for prefix, count, run, k, final_detail, detail in batches:
        evidence = CSR_KIND_RUN / run / 'outcomes.tsv'
        outcomes = list(rows(evidence))
        assert len(outcomes) == count and {item['property'] for item in outcomes} == {
            prop for prop in by_property if prop.startswith(prefix)
        }, evidence
        progress, = {Path(item['progress']) for item in outcomes}
        finals = {event['property']: event for event in final_rows(progress)}
        for item in outcomes:
            prop = item['property']
            original_bmc = Path(item['original_bmc'])
            prior, = (event for event in final_rows(original_bmc) if event['property'] == prop)
            assert (prior['status'], prior['detail']) == ('passed', 'bmc depth 10'), prior
            assert (item['engine'], item['k'], item['safety_proved'], item['crisp_final'], item['detail']) == (
                'kind', k, 'yes', 'unknown', final_detail,
            ), item
            assert (finals[prop]['status'], finals[prop]['detail']) == ('unknown', final_detail), progress
            row = by_property[prop]
            assert (row['verdict'], row['depth'], row['evidence']) in (
                ('passed', '10', rel(original_bmc)), ('proved', '', rel(evidence)),
            ), row
            row.update(measurement(
                'proved', 'Crisp / EBMC word-level k-induction · Yices', '', item['wall_s'],
                int(item['memory_peak_bytes']) // 1024, f'cgroup peak for the run shared by {count} properties',
                versions['Crisp'], versions['hw-cbmc'], detail, evidence, original_bmc,
            ))
            row.update(vacuous=TRIGGERED, next_action='Retain the whole-design induction result and d10 antecedent evidence', eta_utc='Settled',
                       work_status='Whole-design unbounded proof complete', alternative_evidence='')


def update_review_schedule(report_rows, now, choices):
    next_day = min(now.date() + dt.timedelta(days=1), dt.date.fromisoformat(DEADLINE))
    checkpoint = f'{next_day:%m-%d} 08:00 UTC review'
    for row in report_rows:
        if INT_COVER_PAUSE.is_file() and row['verdict'] == 'pending':
            if row['work_status'] == 'Whole-chip unbounded safety proved. Infinite extension of the antecedent pending':
                dependency = 'Awaiting original-model extension evidence'
            elif row['work_status'] in ('Local safety obligations proved. Lifting and the original-chip loop remain open', 'Original-chip loop and cut-point PDR proved. Lifting review pending'):
                dependency = row['eta_utc']
            elif row['work_status'] == 'Original assertion passed at d20. Antecedent witness at the same bound pending':
                dependency = 'Awaiting same-bound antecedent evidence or a local unbounded result'
            else:
                dependency = 'Awaiting a local unbounded proof and lifting review' if choices.get('5') == 'b' else 'Awaiting item 5 or a rerunnable approach on a newer version'
            row['eta_utc'] = f'{dependency}, {checkpoint}'
        elif INT_COVER_PAUSE.is_file() and row['verdict'] == 'passed':
            if row['work_status'] in ('Official bounded evidence collected. Local counterexample awaits original-chip validation', 'Original-chip simulation showed a mismatch. Strict certification pending'):
                row['eta_utc'] = f'Bounded evidence collected, original-chip reachability {checkpoint}'
            else:
                row['next_action'] = 'Retain the verified bounded result. Use the Spec 27 lifting criteria for unbounded review'
                row['eta_utc'] = 'Bounded evidence collected. Unbounded run awaits scheduling'
    return checkpoint


def record_local_pdr_attempts(by_property):
    if not LOCAL_PDR_ATTEMPTS.is_file():
        return
    for attempt in rows(LOCAL_PDR_ATTEMPTS):
        prop = attempt['property']
        row = by_property[prop]
        if row['verdict'] != 'pending':
            continue
        journal = ROOT / attempt['progress']
        events = [event for event in rows(journal) if event['property'] == prop]
        assert any(event['stage'] == 'local' and event['instance'] == attempt['instance']
                   and event['status'] == attempt['local_status'] for event in events), journal
        finals = [event for event in events if event['stage'] == 'final']
        if finals:
            assert any(event['status'] == attempt['final_status'] for event in finals), journal
        else:
            cli = ROOT / attempt['cli']
            assert attempt['final_status'] == 'unknown'
            assert any(line.split(maxsplit=2)[:2] == [prop, 'unknown'] and 'timeout after ' in line
                       for line in cli.read_text().splitlines()), cli
        assert (ROOT / attempt['versions']).is_file()
        instance = attempt['instance'].removeprefix(prop.split('.', 1)[0] + '.')
        row['detail'] += (
            f". #55 local trial targeted {instance} and ran for {attempt['wall_s']} seconds, with a cgroup peak of {attempt['cgroup_peak_mib']} MiB. "
            + attempt['detail']
        )
        row['alternative_evidence'] = rel(journal)
        row['work_status'] = f"Local proof point checked. Blocked at {attempt['phase']}"
        row['next_action'] = 'Retain the original lowering conditions while EBMC checks the temporal conversion blocker'
        if attempt['phase'] == 'PDR \u9650\u65f6':
            row['work_status'] = 'Local proof point checked. PDR timed out'
            if prop == FLOAT_ZERO:
                row['next_action'] = 'Check the original read port 2 and zero-address bypass. Prove local safety on a small projection'
            elif prop.endswith('.c_loop_end__chip_zero_stays_zero'):
                row['next_action'] = 'Use a directed program on the original chip to check the suspected decrement of a zero readback'
                if LOOP_ZERO_REPORT.is_file():
                    assert not list(rows(LOOP_ZERO_PROGRAM / 'antecedent-hits.tsv'))
                    window = {event['relative']: event for event in rows(LOOP_ZERO_PROGRAM / 'window.tsv')}
                    assert (window['c8']['actual_op'], window['c9']['actual_op']) == ('0', '8'), window
                    row['detail'] += '. In the directed original-chip simulation, LOOP_DEC operated on zero in gp1 at #149 and read back all 1s at #155. The original window requires PASS at #152. It issued at #153. No complete antecedent in 240 cycles'
                    row['next_action'] = 'Adjust original fetch alignment so the second PASS occurs three cycles after LOOP_DEC, then check the original consequent'
                    row['work_status'] = 'The original-chip decrement behavior was reproduced. The original antecedent has yet to match'
                    row['alternative_evidence'] = rel(LOOP_ZERO_REPORT)
                    if LOOP_ZERO_ALIGNED.is_file():
                        for name, c3, c8 in [('loop-back-max', 161, 166), ('loop-back-refill-gap', 174, 179)]:
                            trial = LOOP_ZERO_PROGRAM / name
                            events_by_tick = {int(event['actual']): event for event in rows(trial / 'window.tsv')}
                            assert events_by_tick[c3]['actual_op'] == '0' and events_by_tick[c8]['actual_op'] == '8'
                            assert not list(rows(trial / 'antecedent-hits.tsv'))
                        row['detail'] += '. Two structured back jumps aligned the second PASS with c8. FP stalls made c3 idle in both runs. Complete trigger count remains 0'
                        row['next_action'] = 'Keep the c8 back-jump alignment and make the first same-index PASS issue at c3 in a follow-up'
            else:
                row['next_action'] = 'Keep the two LOAD request stages and destination address. Check reusable local writeback cut points'


def record_local_pdr_starts(by_property, now):
    if not LOCAL_PDR_STARTS.is_file():
        return
    for start in rows(LOCAL_PDR_STARTS):
        row = by_property[start['property']]
        if row['verdict'] != 'pending':
            continue
        events = {event['event']: event for event in rows(ROOT / start['timing'])}
        assert events['crisp_pid']['detail'] == start['pid'], start
        assert (ROOT / start['progress']).is_file(), start
        began = dt.datetime.fromisoformat(events['start']['utc'])
        deadline = began + dt.timedelta(seconds=int(start['limit_s']))
        if 'end' in events or now >= deadline:
            continue
        row['work_status'] = 'The second batch of local PDR has started'
        row['next_action'] = f"Started at {began:%H:%M:%S} UTC. Check lowering, the original assertion, and the antecedent by phase"
        row['eta_utc'] = f'{deadline:%m-%d %H:%M:%S} UTC task deadline'
        row['alternative_evidence'] = start['progress']
        stage_log = (ROOT / start['timing']).with_name('worker-stage.log')
        if stage_log.is_file() and 'ic3_solvert::analyze_initial_state' in stage_log.read_text():
            row['detail'] += '. After lowering with the new version, the run reached the new IC3 initial-state SAT query'
            row['work_status'] = 'The second local PDR batch reached IC3'


def record_fp0_cut(by_property):
    row = by_property[FLOAT_ZERO]
    if row['verdict'] != 'pending' or not FP0_CUT_REPORT.is_file() or not FP0_CUT_PROGRESS.is_file():
        return
    event, = final_rows(FP0_CUT_PROGRESS)
    assert (event['property'], event['status']) == ('fp0_cut.fp0__chip_zero', 'proved'), event
    row['detail'] += '. PDR passed on the small projection for reading register zero in 0.064 seconds at 21.69 MiB. Independent wiring review confirmed the safety result lifts. Infinite extension on the original chip remains to be proved'
    row['next_action'] = 'Retain the reviewed whole-chip unbounded safety result and obtain infinite extension for the original-chip antecedent'
    row['work_status'] = 'Whole-chip unbounded safety proved. Infinite extension of the antecedent pending'
    row['alternative_evidence'] = rel(FP0_CUT_REPORT)
    record_pr57_bounded(
        row, FP0_BMC, 5,
        'The official same-bound check with the complete original RTL, single-cycle cold reset, and zero assumptions passed nonvacuously. #3/#4 match the antecedent and #5 samples the original consequent. '
        'Retain the d20 antecedent timeout and lifted unbounded safety. Infinite extension on the original chip remains to be proved. ',
    )


def record_gp0_evidence(by_property):
    row = by_property[SCALAR_STARTUP + '.gp0__chip_zero']
    if row['verdict'] == 'pending':
        record_pr57_bounded(
            row, GP0_BMC, 5,
            'The official same-bound check with the complete original RTL, single-cycle cold reset, and zero assumptions passed nonvacuously. The existing original-chip waveform matches the antecedent at #1 and samples the consequent at #3. '
            'Retain the independent d20 check of the original assertion with no counterexample. Infinite extension on the original chip remains to be proved. ',
        )
    replay = GP0_CUT_RUN / 'replay.txt'
    if row['verdict'] == 'passed' and replay.is_file():
        assert 'antecedent=#44, mux=#45, first_bad=#46, inner=True, outer=True' in replay.read_text()
        assert re.search(r'gp0_cut\.gp0__chip_zero\s+refuted\s+', (GP0_CUT_RUN / 'stdout').read_text())
        row['detail'] += '. On the control cut, LD_INT writes gp0 at #43 and PASS_ADDR reads gp0 at #44. The free nonzero SRAM return at #45 causes a local mismatch at #46 through the real forwarding path. Original-chip issue and data reachability need separate evidence'
        row.update(work_status='Official bounded evidence collected. Local counterexample awaits original-chip validation',
                   alternative_evidence=rel(GP0_CUT_REPORT if GP0_CUT_REPORT.is_file() else replay),
                   next_action='Check the actual decode of a zero destination, nonzero writeback, and next-cycle PASS to determine whether the local counterexample is reachable on the original chip')
        audit = REF / 'evidence/spec27/gp0-cut-refuted-boundary-audit.md'
        if audit.is_file():
            row['detail'] += '. Independent static review confirmed that the original decode allows a zero-destination writeback immediately followed by PASS_ADDR. The actual bad frame and extension on the original chip still need review'
            row.update(other_evidence=rel(audit),
                       next_action='Use original-chip top-level fetch to replay LUI writing gp0 followed by PASS_ADDR reading gp0. Check the bad frame and trace tail')
    if row['verdict'] == 'passed' and (GP0_PROGRAM / 'property.tsv').is_file():
        sample, = list(rows(GP0_PROGRAM / 'property.tsv'))
        assert (sample['antecedent_sample'], sample['consequent_sample'], sample['observed_gp_out_1_hex'], sample['result']) == (
            '43', '45', '00001000', 'finite_mismatch',
        )
        row['detail'] += '. Directed whole-chip simulation matches the antecedent at #43 and samples 0x1000 at #45. #64→#65 is a candidate back edge in the observed state. Strict certification remains to be proved'
        row.update(work_status='Original-chip simulation showed a mismatch. Strict certification pending',
                   other_evidence=rel(GP0_PROGRAM / 'README.md'),
                   next_action='Independently review the original property and trace tail, then assess strict original-model certification for the single back edge')
        if GP0_PROGRAM_AUDIT.is_file():
            assert '\u539f\u7247\u6709\u9650\u5931\u914d\u8bc1\u636e\u72ec\u7acb\u6838\u9a8c\u5b8c\u5168\u901a\u8fc7\uff08CONFIRMED\uff09' in GP0_PROGRAM_AUDIT.read_text()
            row.update(measurement(
                'refuted', 'Verilator 5.037 · directed original-chip simulation', '', '0.09',
                int((GP0_PROGRAM / 'memory.peak').read_text()) // 1024, 'Tracked build and simulation cgroup peak', '', '',
                'Under the original single-cycle cold reset and top-level TileLink inputs, #43 matches the antecedent. #45 reads 0x1000, while the original consequent requires zero. Independent review passed. Record it under Leiqi\'s per-property acceptance criteria. Retain the historical d5 pass',
                GP0_PROGRAM / 'property.tsv', GP0_BMC / 'SUMMARY.txt',
            ))
            row.update(alternative_evidence=rel(GP0_PROGRAM_AUDIT), waveform=rel(GP0_PROGRAM / 'gp0.vcd'),
                       next_action='Retain the original-chip counterexample waveform and rerun inputs', eta_utc='Evidence collected', work_status='Counterexample recorded')


def record_store_cut(by_property):
    row = by_property['plena_isa_chip_int_effects.s_st_int__chip_registers_unchanged']
    if row['verdict'] != 'pending' or not STORE_CUT_REPORT.is_file():
        return
    journal, = STORE_CUT_RUN.glob('crisp-out/*/progress-*.tsv')
    assert not list(rows(journal)), journal
    assert 'unknown  29.004 s  timeout after 29 s' in (STORE_CUT_RUN / 'stdout.log').read_text()
    row['detail'] += '. The STORE cut retains the original write enable, address, and forwarding, with four free result data signals. Local PDR timed out at 29.004 seconds with a sampled peak of 89.38 MiB. The TSV has only its header. A collection race missed Crisp\'s exit code'
    row['next_action'] = 'Prove the write and forwarding conditions after draining separately, then check equality of the two readbacks'
    row['work_status'] = 'STORE cut mapped. Local PDR reached its time limit'
    row['alternative_evidence'] = rel(STORE_CUT_REPORT)
    if STORE_OBLIGATIONS_REPORT.is_file():
        control, = STORE_OBLIGATIONS_RUN.glob('control/crisp-out/*/progress-*.tsv')
        read, = STORE_OBLIGATIONS_RUN.glob('read/crisp-out/*/progress-*.tsv')
        control_result, = final_rows(control)
        read_result, = final_rows(read)
        assert control_result['status'] == 'proved', control
        assert (read_result['status'], read_result['detail']) == ('unknown', 'proved; vacuity check timed out'), read
        row['detail'] += '. Of the two same-event obligations, GP drain and forwarding were proved by PDR in 9.730 seconds. Word-level induction proved readback isolation safety. Antecedent certification timed out at 44.011 seconds'
        row['next_action'] = 'Independently verify both obligations refer to the same event. Obtain an original-chip trigger with a concrete STORE program, then verify the tail loop'
        row['work_status'] = 'Two local safety obligations proved. Lifting and infinite extension of the original-chip trigger await review'
        row['alternative_evidence'] = rel(STORE_OBLIGATIONS_REPORT)
    if (STORE_PROGRAM / 'match.tsv').is_file():
        match = {int(item['sample']): item for item in rows(STORE_PROGRAM / 'match.tsv')}
        assert [int(match[i]['assigned_int_op'], 16) for i in range(144, 155)] == [0, 0, 0, 8, 0, 7, 0, 0, 0, 8, 0]
        assert match[147]['rs1'] == match[153]['rs1'] and match[149]['gp_out_1'] == match[155]['gp_out_1']
        row['detail'] += '. The two obligations lift to whole-chip safety after independent review. The directed original-chip program matches the complete antecedent at #144–154 and reads 145 at #155. Infinite extension on the original model remains to be proved'
        row['next_action'] = 'Replay the triggering top-level inputs and check the full-state back edge at the original-chip tail'
        row['work_status'] = 'Whole-chip unbounded safety proved. Infinite extension of the antecedent pending'
    if STORE_CLOSURE.is_file():
        row['detail'] += '. Full-hierarchy simulation found a candidate self-loop at #175→#176. Official certification on the original model is pending'
        row['other_evidence'] = rel(STORE_CLOSURE)
    if STORE_SCALE.is_file():
        row['detail'] += '. Yices measured peaks of 1.81/4.99 GiB at 6/21 frames. The measured slope projects over 32 GiB at 155/177 frames'
        row['next_action'] = 'Fit the concrete program into the first fetch burst, then choose a shorter bound for original-chip loop certification'
        row['eta_utc'] = 'Short-program trigger and resource review pending'
        row['other_evidence'] = rel(STORE_SCALE)
    if (FIRST_FILL / 'prediction-vs-observation.tsv').is_file():
        check_first_fill('store')
        row['detail'] += '. Original-chip simulation with a single fetch fill triggers at #37–47 and gives equal values in the consequent at #48. #68→#69 is a shorter candidate simulation back edge'
        row.update(next_action='Prepare #68→#69 loop certification with the first-block original-model inputs and await whole-chip resources',
                   other_evidence=rel(FIRST_FILL / 'README.md'), waveform=rel(FIRST_FILL / 'store/trace.vcd'))
        if FIRST_FILL_STORE_SUB_AUDIT.is_file():
            row['detail'] += '. Neon independently checked the finite STORE trigger and the #68→#69 simulation candidate'
            row['other_evidence'] = rel(FIRST_FILL_STORE_SUB_AUDIT)
    if (STORE_FIXED / 'result.tsv').is_file():
        result, = rows(STORE_FIXED / 'result.tsv')
        row['detail'] += '. ' + result['detail']
        row.update(next_action=result['next_action'], work_status=result['work_status'],
                   eta_utc='Fixed-back-edge trial review pending', other_evidence=rel(STORE_FIXED / 'README.md'))
    if STORE_TOTALITY_TRIAGE.is_file():
        row['detail'] += '. EBMC independently reproduced the native check\'s boundaries for packed struct/bv, member, index/with, and combinational loops. Whole-chip totality remains to be proved'
        row.update(next_action='Retain the original query and totality triage. Matching whole-chip back-edge and totality trials are paused',
                   eta_utc='Await backend evidence and strict original-model extension')
    if STORE_SPEC16_REPORT.is_file():
        report = STORE_SPEC16_REPORT.read_text()
        assert '0.52780%' in report and '33,966 \u4e2a\u81ea\u7531\u7b26\u53f7' in report
        row['detail'] += ('. EBMC Spec16 statically reduces the fixed-back-edge query. The prefix before check-sat shrank by 0.52780%, '
                          'with 21,624 boundary equalities retained. The native footer missed 33,966 free symbols. A supplemental read table was generated. '
                          'Strict original-model extension remains to be proved. Whole-chip trials paused')
        row.update(next_action='Retain the original query, totality triage, and Spec16 supplemental read table. Whole-chip trials paused',
                   other_evidence=rel(STORE_SPEC16_REPORT))


def record_scalar_memory_and_forwarding(by_property):
    row = by_property[INT_MEMORY]
    if row['verdict'] == 'pending' and (INT_MEMORY_FIRST_FILL / 'results.tsv').is_file():
        observed, = rows(INT_MEMORY_FIRST_FILL / 'results.tsv')
        assert tuple(observed[key] for key in (
            'complete_original_hits', 'store_addr_at_43', 'load_addr_at_45',
            'actual_gp_write_addr_at_46', 'all_checks_pass', 'stable_from', 'next_stable_sample',
        )) == ('1', '5', '5', '3', '1', '64', '65'), observed
        row['detail'] += ('. The original chip\'s first block matches the complete antecedent once at #37–47. The #43 write and #45 read both use physical SRAM word 5. '
                          'At #46, both LOAD address stages align, with same-cycle write-through on RF port 1. The #48 comparison is equal. '
                          'Data is all zero, so this is recorded as a finite trace. #64→#65 is a candidate simulation back edge')
        row.update(work_status='Finite original-chip antecedent checked. A/B/C local obligations and strict extension remain to be proved',
                   next_action='Wait for independent review of the A/B/C mapping, then schedule local obligations',
                   eta_utc='Awaiting independent mapping review and verification of the finite diagnostic', alternative_evidence=rel(INT_MEMORY_LOCAL_REPORT),
                   other_evidence=rel(INT_MEMORY_FIRST_FILL / 'README.md'),
                   waveform=rel(INT_MEMORY_FIRST_FILL / 'int-memory/trace.vcd'))
        if INT_MEMORY_LIFT_AUDIT.is_file():
            row['detail'] += ('. Opus\'s independent resampling in section 5 confirms one complete antecedent match. All-zero data cannot distinguish the consequent. '
                              'Opus separately checked the original cycle-by-cycle A/B/C mapping. Strict original-chip extension remains to be proved')
            row.update(alternative_evidence=rel(INT_MEMORY_LIFT_AUDIT), next_action='Schedule three local obligations using the independently reviewed mapping',
                       eta_utc='Awaiting the three local results and strict extension')
        if INT_MEMORY_LOCAL_RESULTS.is_file():
            local = list(rows(INT_MEMORY_LOCAL_RESULTS))
            assert [(r['phase'], r['main_safety'], r['antecedent'], r['final'], r['wall_s']) for r in local] == [
                ('A', 'proved', 'timeout', 'unknown', '119.002'),
                ('B', 'proved', 'certified', 'proved', '2.402'),
                ('C', 'proved', 'timeout', 'unknown', '119.001'),
            ], local
            assert all(r['oom_kill'] == '0' and (INT_MEMORY_LOCAL_INPUTS / r['progress']).is_file() for r in local)
            row['detail'] += ('. The main safety outcomes for A/B/C were all proved. The reviewed cycle-by-cycle handoff composes them into whole-chip unbounded main safety. '
                              'A antecedent certification reached the limit at 119.002 seconds and C at 119.001 seconds. Both finals were unknown. '
                              'B was certified in 2.402 seconds, final proved. Strict whole-chip extension remains to be proved')
            row.update(work_status='Whole-chip unbounded main safety proved. Strict extension remains open', next_action='Retain all three original finals and the combination evidence. Strict original-chip extension remains to be proved',
                       eta_utc='Awaiting strict original-chip extension', other_evidence=rel(INT_MEMORY_LOCAL_INPUTS / 'README.md'))

    row = by_property['plena_isa_chip_interface_effects.s_add_int__chip_dependent_forwarding']
    if row['verdict'] == 'pending' and (FIRST_FILL_ADD_FORWARD / 'results.tsv').is_file():
        observed, = rows(FIRST_FILL_ADD_FORWARD / 'results.tsv')
        assert tuple(observed[key] for key in ('complete_original_hits', 'all_checks_pass', 'stable_from',
                                               'next_stable_sample')) == ('1', '1', '64', '65'), observed
        row['detail'] += ('. Candidate F matches the complete original-chip antecedent at #37–46. At #44 the original ADD result writes gp3 and forwards to port 1. '
                          'Port 2 retains gp1. At #45 the original ADD result writes gp4 with same-cycle RF write-through. The consequent is equal at #47. '
                          'All-zero data is recorded as a finite trace. #64→#65 is a candidate simulation back edge')
        if ADD_FORWARD_AUDIT.is_file():
            row['detail'] += '. Opus\'s independent resampling in section 5 confirms one complete antecedent match. All-zero data cannot distinguish the consequent. Strict original-chip extension remains to be proved'
        row.update(work_status='Finite original-chip antecedent checked. Local safety and strict extension remain to be proved',
                   next_action='The local data obligation retains original port 2, forwarding, and the ADD result register', eta_utc='Awaiting local proof and strict extension',
                   alternative_evidence=rel(ADD_FORWARD_AUDIT), other_evidence=rel(FIRST_FILL_ADD_FORWARD / 'README.md'),
                   waveform=rel(FIRST_FILL_ADD_FORWARD / 'add-forward/trace.vcd'))
        if (ADD_FORWARD_RESULTS / 'proof-results.tsv').is_file():
            control, data = rows(ADD_FORWARD_RESULTS / 'proof-results.tsv')
            assert (control['phase'], data['phase']) == ('control', 'data')
            if all(r['main_safety'] == 'proved' for r in (control, data)):
                row['detail'] += '. The local control and data main safety results are both proved. The reviewed 38 handoff facts compose them into original-chip unbounded main safety'
                row.update(work_status='Whole-chip unbounded main safety proved. Strict extension remains open', eta_utc='Awaiting strict original-model extension',
                           next_action='Retain both original finals and the combination evidence. Strict original-chip extension remains to be proved')
            for label, result in (('Control', control), ('Data', data)):
                timing = f", antecedent certification reached the limit at {result['wall_s']} seconds" if result['antecedent'] == 'timeout' else ''
                row['detail'] += f". {label} main safety {result['main_safety']}, final {result['final']}{timing}"
            row['other_evidence'] = rel(ADD_FORWARD_RESULTS / 'README.md')


def record_load_preserve(by_property):
    row = by_property['plena_isa_chip_int_effects.s_ld_int__chip_other_register']
    report = LOAD_OBLIGATIONS / 'README.md'
    if row['verdict'] != 'pending' or not report.is_file():
        return
    control, = (LOAD_OBLIGATIONS / 'control').glob('crisp-out/*/progress-*.tsv')
    read, = (LOAD_OBLIGATIONS / 'read').glob('crisp-out/*/progress-*.tsv')
    control_event, = final_rows(control)
    read_event, = final_rows(read)
    assert (control_event['property'], control_event['status']) == ('g2_load_control.writeback_isolation', 'proved')
    assert (read_event['property'], read_event['status'], read_event['detail']) == (
        'g2_load_read.readback_isolation', 'unknown', 'proved; vacuity check timed out',
    )
    assert '119.001 s  proved; vacuity check timed out' in (LOAD_OBLIGATIONS / 'read/stdout').read_text()
    record_single_fill(row, FIRST_FILL_LOAD, 'load')
    assert '23/23' in LOAD_LIFT_AUDIT.read_text()
    row['detail'] += ('. At #43 the original SRAM reads physical word 5. The simulation\'s zero value for uninitialized SRAM is used only for the finite waveform. '
                      'Local writeback final proved. Readback main safety proved, antecedent certification reached the limit at 119.001 seconds, final unknown. '
                      'Opus independently verified 23/23 handoff facts lift and checked the finite original-chip VCD. Strict infinite whole-chip extension remains to be proved')
    row.update(work_status='Whole-chip unbounded safety proved. Infinite extension of the antecedent pending',
               next_action='Retain the first-block finite antecedent and independent lifting evidence. Strict original-chip extension remains to be proved', eta_utc='Awaiting strict original-model extension',
               alternative_evidence=rel(LOAD_LIFT_AUDIT), other_evidence=rel(report))


def record_addr2_first_fill(by_property):
    for layout, targets, audit, out1, start, end in (
        ('Q', ('pass_addr_2__chip_reads',), PASS_ADDR2_AUDIT, '0', '66', '67'),
        ('M', ('comp_addr_2__chip_address', 'comp_addr_2__chip_data'), COMP_ADDR2_AUDIT, '5', '68', '69'),
    ):
        run = ADDR2_FIRST_FILL / layout
        evidence = run / 'results.tsv'
        if not evidence.is_file():
            continue
        result = list(rows(evidence))
        assert [sample['property'] for sample in result] == list(targets), result
        for sample in result:
            assert tuple(sample[key] for key in ('complete_original_hits', 'post_equal_at_48', 'first_stall',
                                                  'gp_out_1_at_48', 'gp_out_2_at_48', 'stable_from',
                                                  'next_stable_sample')) == ('1', '1', '46', out1, '7', start, end), sample
            row = by_property['plena_isa_chip_interface_effects.' + sample['property']]
            if row['verdict'] != 'pending':
                continue
            row['detail'] += (f'. Opus independently resampled candidate {layout} in section 4. The complete original #41–47 antecedent matches once. '
                              f'The first stall is #46, and #48 outputs {out1}/7, satisfying the original consequent. #{start}→#{end} is a candidate simulation back edge. '
                              'Strict original-chip extension remains to be proved')
            row.update(work_status='Finite original-chip antecedent checked. Strict extension remains to be proved', next_action='Retain the finite original-chip waveform and independent cycle-by-cycle check',
                       eta_utc='Awaiting local proof and strict original-model extension', alternative_evidence=rel(audit),
                       other_evidence=rel(evidence), waveform=rel(run / 'trace.vcd'))

    results_path = ADDR2_OBLIGATIONS / 'proof-results.tsv'
    if not results_path.is_file() or not ADDR2_LIFT_AUDIT.is_file():
        return
    results = list(rows(results_path))
    expected = (
        ('pass', 'pass_addr_2__chip_reads', '119.002'),
        ('comp_address', 'comp_addr_2__chip_address', '119.001'),
        ('comp_data', 'comp_addr_2__chip_data', '119.001'),
    )
    assert len(results) == len(expected), results
    for result, (phase, prop, wall) in zip(results, expected):
        local_prop = f'addr2_projection.{prop}'
        assert tuple(result[key] for key in ('phase', 'property', 'main_safety', 'antecedent', 'final',
                                             'wall_s', 'oom_kill')) == (
            phase, local_prop, 'proved', 'timeout', 'unknown', wall, '0'
        ), result
        progress = ADDR2_OBLIGATIONS / result['progress']
        final, = final_rows(progress)
        assert (final['property'], final['status'], final['detail']) == (
            local_prop, 'unknown', 'proved; vacuity check timed out'
        ), final
        row = by_property[f'plena_isa_chip_interface_effects.{prop}']
        if row['verdict'] == 'pending':
            row['detail'] += (f'. Local unbounded main safety is proved. Opus independently checked that it lifts to the original property\'s unbounded main safety. '
                              f'Local antecedent certification reached the limit at {wall} seconds, final unknown, no OOM. Strict original-model extension remains to be proved')
            row.update(work_status='Whole-chip unbounded main safety proved. Strict extension remains open',
                       next_action='Retain Opus\'s mapping, the finite Q/M waveforms, and the original final. Strict original-chip extension remains to be proved',
                       eta_utc='Awaiting strict original-model extension', other_evidence=rel(progress))


def record_vector_sub_vf(by_property):
    if not VECTOR_SUB_VF_AUDIT.is_file():
        return
    conditions = ('rst', 'ele', 'red', 'a_valid', 'b_valid', 's_valid')

    def sampled(row):
        return tuple(row[key] for key in conditions)

    for opcode, directory, lane in (('2', 'vsubvf-sub2', 'be0'), ('9', 'vsubvf-rsub9', '3e0')):
        name = f'plena_isa_chip_vector_fp12.v_sub_vf__chip_result_{opcode}'
        row = by_property[name]
        if row['verdict'] != 'pending':
            continue
        run = VECTOR_SUB_VF_RUNS / directory
        for line in (run / 'evidence.sha256').read_text().splitlines():
            digest, filename = line.split()
            assert sha256((run / filename).read_bytes()).hexdigest() == digest, filename
        samples = run / 'samples.tsv'
        observed = {int(item['sample']): item for item in rows(samples)}
        assert [i for i, item in observed.items() if item['rst'] == '1'] == [0]
        assert all(sampled(observed[i]) == ('0',) * 6 for i in (*range(1, 69), 70, *range(72, 84)))
        assert [i for i, item in observed.items()
                if sampled(item) == ('0', opcode, '0', '0', '0', '0') and item['broadcast'] == '1'] == [69]
        assert [i for i, item in observed.items()
                if sampled(item) == ('0', '0', '0', '1', '0', '1')] == [71]
        assert observed[71]['a'] == '0' * 21 + '3e0' and observed[82]['write_req'] == '1'
        # The reused sampler's reference column is for VV. Use the audited VF reference.
        assert observed[84]['actual'] == lane * 7 + '000'
        row['detail'] += (f'. Opus\'s finite positive original-chip example matches the complete antecedent once. Execution is at #69, sampling at #71, and write request is 1 at #82. '
                          f'At #84 the actual value matches the original VF reference. lane0 is 0x000 and lane1–7 are 0x{lane}. '
                          'Strict original-model extension and the whole-chip conclusion remain open')
        row.update(work_status='Finite positive original-chip example checked. Whole-chip outcome pending',
                   next_action='Retain the finite positive original-chip example and recomputed reference. Strict extension remains to be proved',
                   eta_utc='Awaiting strict original-model extension', alternative_evidence=rel(VECTOR_SUB_VF_AUDIT),
                   other_evidence=rel(samples), waveform=rel(run / 'replay.vcd'))


def record_vector_add_mul(by_property):
    for directory, opcode, write_sample, compare in VECTOR_ADD_MUL_CASES:
        run = VECTOR_ADD_MUL_RUNS / directory
        report = run / 'REPORT.md'
        if not report.is_file():
            continue
        name = f"plena_isa_chip_vector_fp12.v_{directory.replace('-', '_')}__chip_result_{opcode}"
        row = by_property[name]
        if row['verdict'] != 'pending':
            continue
        for line in (run / 'evidence.sha256').read_text().splitlines():
            digest, filename = line.split()
            assert sha256((run / filename).read_bytes()).hexdigest() == digest, filename
        result, = rows(run / 'result.tsv')
        assert tuple(result[key] for key in ('property', 'status', 'anchor', 'command', 'packet',
                                             'write_sample', 'write_req', 'compare', 'native_strict_certification')) == (
            name, 'finite_match', '1', '69', '71', write_sample, '1', compare, 'not_obtained'
        ), result
        samples = run / 'property-window.tsv'
        observed = {item['sample']: item for item in rows(samples)}
        compare_row = observed[compare]
        assert observed[write_sample]['write_req'] == compare_row['original_write_request'] == '1'
        assert compare_row['actual'] == compare_row['original_reference'] == result['actual'] == result['reference']
        waveform = run / 'replay.vcd'
        assert sha256(waveform.read_bytes()).hexdigest() == result['waveform_sha256']
        row['detail'] += (f". sol1's frozen original-chip replay matches the complete antecedent once. Issue is at #69, sampling at #71, and write request equals 1 at #{write_sample}. "
                          f"At #{compare} both the actual value and original reference are 0x{result['actual']}. Native strict certification and infinite extension remain to be proved")
        row.update(work_status='Finite positive original-chip example checked. Whole-chip outcome pending',
                   next_action='Retain the finite positive original-chip example and original reference. Strict extension remains to be proved',
                   eta_utc='Awaiting strict original-model extension', alternative_evidence=rel(report),
                   other_evidence=rel(samples), waveform=rel(waveform))


def record_vector_operand_sweep(by_property):
    if not VECTOR_SWEEP_AUDIT.is_file():
        return
    checksums = {}
    for line in (VECTOR_SWEEP_RUN / 'evidence.sha256').read_text().splitlines():
        digest, filename = line.split(maxsplit=1)
        checksums[filename] = digest
    for name in VECTOR_SWEEP_CASES:
        row = by_property[f'plena_isa_chip_vector_fp12.{name}']
        if row['verdict'] != 'pending':
            continue
        filename = f'cases/{name}/sweep.tsv'
        table = VECTOR_SWEEP_RUN / filename
        assert sha256(table.read_bytes()).hexdigest() == checksums[filename], filename
        sweep = list(rows(table))
        assert [int(item['case']) for item in sweep] == list(range(32)), filename
        for item in sweep:
            assert tuple(item[key] for key in ('rc', 'debug_ok', 'hits', 'write_req', 'ok')) == (
                '0', 'True', '1', '1', 'True'
            ) and item['actual'] == item['reference'], (name, item)
        row['detail'] += '. Opus\'s original-chip operand sweep matched the complete antecedent 32/32 times, satisfied the consequent 32/32 times, and found 0 mismatches'
        row['other_evidence'] = rel(table)


def record_add_int_chip_refutation(by_property, choices):
    if choices.get('6') != 'a' or not ADD_INT_CHIP_AUDIT.is_file():
        return
    run = ADD_INT_CHIP_RUN
    checksums = dict(reversed(line.split(maxsplit=1)) for line in (run / 'evidence.sha256').read_text().splitlines())
    for filename in ('window.tsv', 'original-property.sv.txt', 'replay.vcd', 'top-inputs.tsv'):
        assert sha256((run / filename).read_bytes()).hexdigest() == checksums[filename], filename
    observed = {int(item['sample']): item for item in rows(run / 'window-all.tsv')}
    assert all(observed[cycle]['rst'] == '0' for cycle in range(51, 58))
    assert observed[51]['op'] != '4'
    first, idle, add, last = (observed[cycle] for cycle in range(52, 56))
    assert (first['op'], first['rs1'], first['rs2']) == ('8', '0', '5')
    assert idle['rd'] not in (first['rs1'], first['rs2'])
    assert add['op'] == '1' and add['rd'] != '0' and (add['rs1'], add['rs2']) == (first['rs1'], first['rs2'])
    assert last['op'] == '8' and last['rs1'] == add['rd']
    actual = int(observed[57]['o1'], 16)
    reference = (int(add['o1'], 16) + int(add['o2'], 16)) & 0xffffffff
    assert (actual, reference) == (0x00000007, 0x0000012a)
    wall = re.search(r'walltime ([\d.]+) s', (run / 'sim.log').read_text())[1]
    peak = int((run / 'memory-peak.txt').read_text()) // 1024
    row = by_property[ADD_INT_CHIP]
    detail = (f'Opus\'s original-chip replay matches the complete original antecedent at #52–#55. At #57 the actual value is 0x{actual:08x} and the original reference is 0x{reference:08x}. '
              'Recorded as a finite counterexample under Spec 44 item 6a. Native strict certification was not obtained. Historical whole-chip solver record. ' + row['detail'])
    row.update(measurement('refuted', 'Verilator 5.037 · directed original-chip simulation', '', wall, peak,
                           'Simulation wall time and cgroup peak', '', '', detail, run / 'window.tsv', run / 'sim.log'))
    row.update(work_status='Recorded under item 6a', next_action='Retain the finite original-chip counterexample and strict certification status',
               eta_utc='Settled', alternative_evidence=rel(ADD_INT_CHIP_AUDIT), waveform=rel(run / 'replay.vcd'))


def record_scalar_gp0_forwarding(by_property, choices):
    if choices.get('6') != 'a' or not SCALAR_GP0_SIX_AUDIT.is_file():
        return
    peak = int((SCALAR_GP0_SIX_RUN / 'memory-peak.txt').read_text()) // 1024
    for op, compare, expected in (
        ('s_addi_int', 57, (0x00000045, 0x00000168)),
        ('s_sub_int', 57, (0xfffffff9, 0x0000011c)),
        ('s_mul_int', 58, (0x00000000, 0x000007f5)),
    ):
        run = SCALAR_GP0_SIX_RUN / op
        for line in (run / 'evidence.sha256').read_text().splitlines():
            digest, filename = line.split(maxsplit=1)
            if filename in ('window.tsv', 'replay.vcd', 'original-property.sv.txt', 'top-inputs.tsv'):
                assert sha256((run / filename).read_bytes()).hexdigest() == digest, filename
        window = run / 'window.tsv'
        observed = {int(item['sample'][1:]): item for item in rows(window)}
        assert all(observed[cycle]['rst'] == '0' for cycle in range(51, compare + 1))
        assert all(observed[cycle]['atom_holds'] == 'True' for cycle in range(52, compare - 1))
        assert observed[51]['assigned_int_op'] == '2' and observed[52]['s_rs1'] == '0'
        packet = observed[54]
        lhs, rhs = int(packet['gp_out_1'], 16), int(packet['gp_out_2'], 16)
        reference = {'s_addi_int': lhs + int(packet['s_imm'], 16),
                     's_sub_int': lhs - rhs, 's_mul_int': lhs * rhs}[op] & 0xffffffff
        actual = int(observed[compare]['gp_out_1'], 16)
        assert (actual, reference) == expected, (op, actual, reference)
        wall = re.search(r'walltime ([\d.]+) s', (run / 'sim.log').read_text())[1]
        row = by_property[f'{SCALAR_STARTUP}.{op}__chip_result']
        detail = (f'Opus\'s original-chip replay matches the complete original antecedent at #52–#{compare - 2}. '
                  f'At #{compare} the actual value is 0x{actual:08x} and the original reference is 0x{reference:08x}. '
                  'The counterexample exercises gp0 forwarding and is recorded under Spec 44 item 6a. Native strict certification was not obtained. Historical whole-chip solver record. '
                  + row['detail'])
        row.update(measurement('refuted', 'Verilator 5.037 · directed original-chip simulation', '', wall, peak,
                               'Simulation wall time and cgroup peak shared by three properties', '', '', detail, window, run / 'sim.log'))
        row.update(work_status='Recorded under item 6a', next_action='Retain the finite original-chip counterexample and strict certification status',
                   eta_utc='Settled', alternative_evidence=rel(SCALAR_GP0_SIX_AUDIT), waveform=rel(run / 'replay.vcd'))
    for op, explanation in (
        ('s_lui_int', 'PASS at t+1 reads rd@t. The original property requires rd@t to be nonzero, so the window has no gp0 read'),
        ('c_loop_start', 'PASS at t+1 reads rd@t. The original property requires rd@t to be nonzero, so the window has no gp0 read'),
        ('c_loop_end', 'The original decoder sets rs1=rd at t+2. The original property requires rs1@t=rs1@t+2 and nonzero rd@t+2, so the PASS read address at t is nonzero'),
    ):
        row = by_property[f'{SCALAR_STARTUP}.{op}__chip_result']
        if row['verdict'] == 'pending':
            row['detail'] += '. Opus checked that the gp0 forwarding mechanism cannot satisfy this antecedent. ' + explanation
            row['alternative_evidence'] = rel(SCALAR_GP0_SIX_AUDIT)


def record_loop_zero_refutation(by_property, choices):
    if choices.get('6') != 'a' or not LOOP_ZERO_REFUTED_AUDIT.is_file():
        return
    run = LOOP_ZERO_REFUTED_RUN
    for line in (run.parent / 'evidence.sha256').read_text().splitlines():
        digest, filename = line.split(maxsplit=1)
        if filename.startswith(run.name + '/'):
            assert sha256((run.parent / filename).read_bytes()).hexdigest() == digest, filename
    window = run / 'window-all.tsv'
    samples = {int(item['sample']): item for item in rows(window)}
    assert [samples[cycle]['op'] for cycle in range(49, 59)] == ['0', '0', '0', '8', '0', 'd', '0', '0', '8', '0']
    assert all(samples[cycle]['rst'] == samples[cycle]['stall'] == samples[cycle]['brk'] == '0'
               for cycle in range(49, 60))
    assert samples[52]['rs1'] == samples[54]['rs1'] == samples[54]['rd'] == samples[57]['rs1'] == '1'
    assert samples[54]['o1'] == '0' and samples[59]['o1'] == 'ffffffff'
    log = run / 'sim.log'
    wall = re.search(r'walltime ([\d.]+) s', log.read_text())[1]
    row = by_property[LOOP_ZERO_REFUTED]
    detail = ('Opus\'s original chip matches the complete original antecedent at #49–#58. At #59 actual gp_out_1=0xffffffff, and the original consequent requires 0. '
              'Recorded as a finite counterexample under item 6a. No full-state back edge in 600 cycles, and strict infinite extension was not certified. Historical whole-chip solver record. '
              + row['detail'])
    row.update(measurement('refuted', 'Verilator 5.037 · directed original-chip simulation', '', wall, '',
                           'Verilator simulation wall time', '', '', detail, window, log))
    row.update(work_status='Recorded under item 6a', next_action='Retain the finite counterexample and strict certification status',
               eta_utc='Settled', alternative_evidence=rel(LOOP_ZERO_REFUTED_AUDIT), waveform=rel(run / 'replay.vcd'))


def record_decision_seven_witnesses(by_property):
    opus = ADD_INT_CHIP_RUN.parent
    scalar = SCALAR_STARTUP + '.'
    split = 'Local control and data k-induction proved. Final lifting review and independent review passed. '
    cases = (
        (scalar + 's_lui_int__chip_result', SCALAR_CHIP_WITNESS, SCALAR_LIFT_INDEPENDENT,
         opus / 's-int-witness/s_lui_int',
         split + 'Finite original-chip witness for the complete antecedent. The consequent holds at #54 (0x12345000). '),
        (scalar + 'c_loop_start__chip_result', SCALAR_CHIP_WITNESS, SCALAR_LIFT_INDEPENDENT,
         opus / 's-int-witness/c_loop_start',
         split + 'Finite original-chip witness for the complete antecedent. The consequent holds at #54 (5). '),
        (scalar + 'c_loop_end__chip_result', SCALAR_LOOP_END_WITNESS, SCALAR_LIFT_INDEPENDENT,
         opus / 'loop-end-skid/V2_loopstart',
         'Local safety proved and independently reviewed. Finite original-chip witness for the complete antecedent at #65–#68'
         ' (via the skid path, V2 with paired LOOP_START). The consequent holds at #70. '),
        ('plena_isa_chip_interface_effects.comp_addr__chip_effective_address', COMP_ADDR_WITNESS, None,
         opus / 'comp-addr-chip/C_startup',
         'Local control and data proved at k=16 and passed independent review. Finite original-chip witness for the complete antecedent at #37–#43. The consequent holds at #44. '),
        ('plena_isa_chip_int_preserve_g2.c_loop_end__chip_other_register', G2_LOOP_END_WITNESS, LOOP_END_LIFT_AUDIT,
         opus / 'g2-loop-end-chip/targeted/t_PEMP',
         'Finite original-chip witness for the complete antecedent at #37–#47. The consequent holds at #48 (gp1=0, no paired LOOP_START). Safety lifted and independently reviewed. '),
    )
    for name, audit, independent, run, detail in cases:
        row = by_property[name]
        if row['verdict'] != 'pending':
            continue
        row['detail'] += '. ' + detail + 'Strict original-chip extension was not certified. Awaiting decisions item 7'
        row.update(work_status='Safety lifted. Finite positive original-chip example available', next_action='Awaiting decisions item 7',
                   eta_utc='Awaiting item 7', alternative_evidence=rel(audit), waveform=rel(run / 'replay.vcd'),
                   other_evidence=rel(independent or run / 'window.tsv'))


def record_vector_sub_and_reci(by_property, choices):
    row = by_property[VECTOR_SUB_VV]
    if choices.get('6') == 'a' and VECTOR_SUB_AUDIT.is_file():
        wave = VECTOR_SUB_REPLAY / 'replay.vcd'
        samples = VECTOR_SUB_REPLAY / 'samples.tsv'
        observed = {sample['sample']: sample for sample in rows(samples)}
        assert sha256(wave.read_bytes()).hexdigest() == '1701369d903d4427df43ac28de39b859e720c619fbbd3cc177be9e5e0fce2615'
        assert observed['82']['write_req'] == '1' and observed['84']['actual'] == '0' * 21 + '3e0'
        assert observed['84']['reference'] == '0' * 21 + 'be0'
        assert 'exactly 1 antecedent match' in VECTOR_SUB_AUDIT.read_text()
        wall = re.search(r'walltime ([\d.]+) s', (VECTOR_SUB_REPLAY / 'sim.log').read_text())[1]
        peak = int((VECTOR_SUB_REPLAY / 'memory-peak.txt').read_text()) // 1024
        detail = ('Neon independently checked the finite whole-chip counterexample, recorded under Spec 44 item 6a. The complete antecedent matches once. '
                  'At #84 the actual value is 0x3e0 and the original reference is 0xbe0. wreq=1 at #82, two cycles before the comparison. '
                  'Native SVA strict certification and infinite extension were not obtained. Historical whole-chip result. ' + row['detail'])
        row.update(measurement('refuted', 'Verilator 5.037 · directed original-chip simulation', '', wall, peak,
                               'Simulation wall time and build and simulation cgroup peak', '', '', detail, samples, VECTOR_SUB_REPLAY / 'sim.log'))
        row.update(waveform=rel(wave), alternative_evidence=rel(VECTOR_SUB_AUDIT), work_status='Recorded under item 6a',
                   next_action='Retain the finite original-chip counterexample and strict certification status', eta_utc='Settled')

    row = by_property[VECTOR_RECI]
    if row['verdict'] == 'pending' and RECI_LEAF_AUDIT.is_file():
        leaf_wave = RECI_LEAF / 'seq-any-fp.vcd.reci_leaf_diag.reci_leaf_any_counterexample.vcd'
        assert sha256(leaf_wave.read_bytes()).hexdigest() == 'b093d137790e521fefe780953eec8faa2e2120f34a404e0eda91452c4f01263b'
        assert int((RECI_LEAF / 'seq-any-fp.memory.peak').read_text()) == 44961792
        assert re.search(r'(?m)^\[reci_leaf_diag\.reci_leaf_any\].*: REFUTED$', (RECI_LEAF / 'seq-any-fp.log').read_text())
        row['detail'] += ('. Neon\'s single-lane leaf-level finite prefix at d6 produces 0x63f at cycle 6 against the original reference 0x7df, '
                          'in 0.30 seconds at 42.9 MiB. This witness covers only the leaf')
        row.update(alternative_evidence=rel(RECI_LEAF_AUDIT), other_evidence=rel(leaf_wave),
                   work_status='Finite leaf-level counterexample checked. Whole-chip outcome pending', eta_utc='Awaiting original-chip evidence',
                   next_action='Retain the finite leaf-level counterexample while obtaining whole-chip evidence')
    if row['verdict'] == 'pending' and RECI_CHIP_D72_AUDIT.is_file():
        assert int((RECI_CHIP_D72 / 'd72.memory.peak').read_text()) == 24 * 1024 ** 3
        events = dict(line.split() for line in (RECI_CHIP_D72 / 'd72.memory.events').read_text().splitlines())
        assert events['oom_kill'] == '1', events
        transcript = (RECI_CHIP_D72 / 'd72.log').read_text()
        assert transcript.rstrip().endswith('Generating Decision Problem\nProperties')
        assert 'Solving with SMT2' not in transcript and not list(RECI_CHIP_D72.glob('*.vcd'))
        assert '179.76 s' in RECI_CHIP_D72_AUDIT.read_text()
        row['detail'] += '. Original-chip d72 hit the 24 GiB hard cap during Properties elaboration at 179.76 seconds and was OOM-killed. It did not reach Yices, and there was no VCD or property verdict'
        row.update(other_evidence=rel(RECI_CHIP_D72_AUDIT),
                   work_status='Finite leaf-level counterexample checked. Original-chip d72 ran out of memory. Whole-chip outcome pending',
                   next_action='Retain the leaf witness and original-chip d72 resource evidence. Whole-chip certification is pending')
    fixed_report = RECI_FIXED_D72 / 'RUN.md'
    if row['verdict'] == 'pending' and fixed_report.is_file():
        fixed = RECI_FIXED_D72 / 'out'
        assert int((fixed / 'd72.memory.peak').read_text()) == 24 * 1024 ** 3
        assert 'oom_kill 1' in (fixed / 'd72.memory.events').read_text().splitlines()
        systemd_log = (fixed / 'systemd.log').read_text()
        assert 'Finished with result: oom-kill' in systemd_log and 'Service runtime: 4min 45.184s' in systemd_log
        phases = {r['phase']: int(r['monotonic_ns']) for r in rows(fixed / 'phase-boundaries.tsv')}
        assert f"{(phases['property_return'] - phases['property_enter']) / 1e6:.3f}" == '54.663'
        transcript = (fixed / 'd72.log').read_text()
        assert 'Solving with SMT2 QF_AUFBV using Yices' in transcript
        assert not re.search(r'(?im)^\s*(?:SAT|UNSAT|satisfiable|unsatisfiable)\s*$', transcript)
        assert not list(fixed.glob('*.vcd'))
        row['detail'] += ('. The only actual d72 run of the fixed #72 monitor elaborated the property in 54.663 milliseconds and reached Yices. '
                          'The whole service reached the 24 GiB hard cap at 285.184 seconds and ran out of memory. No SAT/UNSAT verdict or VCD')
        row.update(other_evidence=rel(fixed_report),
                   work_status='Both the original and fixed #72 queries ran out of memory at d72. Whole-chip outcome pending',
                   next_action='Retain the OOM records for the original Properties phase and fixed #72 Yices phase, plus the finite leaf witness')

    if choices.get('6') == 'a' and RECI_UNDRIVEN_AUDIT.is_file():
        record_reci_undriven_refutation(row)


def record_reci_undriven_refutation(row):
    run = RECI_UNDRIVEN_RUN / 'runs/case31-lz2'
    zero_control = run.with_name('case31-lz0')
    local = RECI_UNDRIVEN_RUN.parent / 'vec-split5/out/split_v_reci_v_r5-lane0-bmc'
    paths = tuple(path / name for path in (run, zero_control)
                  for name in ('command.txt', 'program.mem', 'samples.tsv', 'replay.vcd')) + (local / 'stdout',)
    manifest = dict(reversed(line.split(maxsplit=1))
                    for line in (RECI_UNDRIVEN_RUN / 'evidence.sha256').read_text().splitlines())
    for path in paths:
        name = ('../' + path.relative_to(RECI_UNDRIVEN_RUN.parent).as_posix()
                if path == local / 'stdout' else path.relative_to(RECI_UNDRIVEN_RUN).as_posix())
        assert sha256(path.read_bytes()).hexdigest() == manifest[name], name
    assert '+lz_hi=2' in (run / 'command.txt').read_text() and '+lz_hi=0' in (zero_control / 'command.txt').read_text()
    assert (run / 'program.mem').read_bytes() == (zero_control / 'program.mem').read_bytes()
    samples = {int(item['sample']): item for item in rows(run / 'samples.tsv')}
    quiet = ('ele', 'red', 'a_valid', 'b_valid', 's_valid')
    assert all(samples[cycle]['rst'] == '0' for cycle in range(152, 167))
    assert (samples[152]['ele'], samples[152]['broadcast']) == ('5', '1')
    assert tuple(samples[154][signal] for signal in ('a_valid', 'b_valid', 's_valid')) == ('1', '0', '1')
    assert all(samples[cycle][signal] == '0' for cycle in range(155, 166) for signal in quiet)
    assert samples[164]['write_req'] == '1'
    assert (samples[166]['actual'][-3:], samples[166]['reference'][-3:]) == ('01f', '7df')
    zero, = (item for item in rows(zero_control / 'samples.tsv') if item['sample'] == '166')
    assert zero['actual'] == zero['reference']
    assert '--bound 24 --finite-prefix' in (local / 'command.txt').read_text()
    assert re.search(r'(?m)^\[split_v_reci_v_r5\.data_lane\[0\]\.lane\].*: REFUTED$', (local / 'stdout').read_text())

    wall = re.search(r'walltime ([\d.]+) s', (run / 'sim.log').read_text())[1]
    detail = (
        'The legal program matches the complete original window at #152–#166. At #166 lane0 gives 0x01F against the original reference 0x7DF. '
        'The original SALT retains default --undriven seq. fp_reciprocal.leading_zeros[5:4] is undriven and free each cycle. '
        'The whole-chip replay selects 2\'b10 for these bits, as allowed by the original model. Local lane0 finite BMC at d24 is also REFUTED. '
        'Default two-state Verilator sets both bits to 0. The comparison with the same program passes, explaining why the earlier simulation showed no mismatch. '
        'Recorded as a finite counterexample under item 6a. Strict infinite extension was not certified. Historical whole-chip result. ' + row['detail']
    )
    row.update(measurement('refuted', 'Verilator 5.037 · original-chip replay with selected undriven values', '', wall, '',
                           'Verilator simulation wall time', '', '', detail, run / 'samples.tsv', local / 'stdout'))
    row.update(waveform=rel(run / 'replay.vcd'), alternative_evidence=rel(RECI_UNDRIVEN_AUDIT),
               work_status='Recorded under item 6a', next_action='Retain original-model undriven semantics, the finite counterexample, and strict certification status',
               eta_utc='Settled')


def record_fp_preserve_prefix(by_property):
    old = FP_PRESERVE_PREFIX / 'd24/outcome.tsv'
    new = FP_PRESERVE_RECEIVED / 'd24/outcome.tsv'
    if not all(path.is_file() for path in (old, new, FP_PRESERVE_PREFIX_AUDIT)):
        return
    third = FP_PRESERVE_FP_STALL / 'd24/outcome.tsv'
    fourth = FP_PRESERVE_MATRIX_CW / 'd24/outcome.tsv'
    fourth_reviewed = fourth.is_file() and FP_PRESERVE_MATRIX_CW_AUDIT.is_file()
    fourth_excluded = fourth_reviewed and FP_PRESERVE_WRITE_REDUCTION_AUDIT.is_file()
    outcomes = [
        (old, ('8', '11', 'SUB_FP', '3.03', '590270464')),
        (new, ('6', '9', 'MUL_FP', '4.67', '588910592')),
    ]
    if third.is_file():
        outcomes.append((third, ('14', '17', 'MUL_FP', '2.85', '594030592')))
    if fourth_reviewed:
        outcomes.append((fourth, ('10', '13', 'ADD_FP', '3.38', '589328384')))
    for path, expected in outcomes:
        result, = rows(path)
        assert tuple(result[key] for key in ('depth', 'raw_final', 'finite_witness', 'oom_kill')) == (
            '24', 'PROVED', '1', '0'
        ), result
        assert tuple(result[key] for key in ('c0', 'c3', 'operation', 'wall_s', 'cgroup_peak_bytes')) == expected, result
        assert (path.parent / result['vcd']).is_file()
        assert (path.parent / 'atomic-samples.tsv').is_file()
    assert 'received_v_reduct_result=1' in FP_PRESERVE_PREFIX_AUDIT.read_text()
    detail = ('. The first common-prefix d24 original cover returned PROVED. Local SUB matches #8–11. '
              'Opus ruled out the earlier trace because received=1 at #6 contradicts original-chip feedback with v_s_out_valid=0. '
              'The only change sets received to the conjunction of v_s_out_valid and a free bit. The next d24 original cover returned PROVED. '
              'Local MUL matches #6–9 in 4.67 seconds, peaking at 588,910,592 B, with no OOM')
    if FP_PRESERVE_RECEIVED_AUDIT.is_file():
        audit = FP_PRESERVE_RECEIVED_AUDIT.read_text()
        assert '#2 \u62cd\u7684\u81ea\u7531\u53cd\u9988' in audit and 'stall_req_from_fp=1' in audit
        detail += '. Opus ruled out the second trace because stall_req_from_fp=1 at #2 conflicts with the original reset timing'
    if third.is_file():
        detail += ('. With received retained and original registered FP stall timing restored, the third d24 original cover returned PROVED. '
                   'Local MUL matches #14–17 in 2.85 seconds, peaking at 594,030,592 B, with no OOM')
    latest = third if third.is_file() else new
    latest_audit = FP_PRESERVE_PREFIX_AUDIT
    next_action = 'Retain the evidence excluding older local traces and the latest VCD. Wait for Opus to check original-chip constraints'
    work_status = 'New local prefix candidate. Whole-chip outcome pending'
    eta = 'New candidate awaits independent review against original-chip constraints'
    if fourth_reviewed:
        audit = FP_PRESERVE_MATRIX_CW_AUDIT.read_text()
        assert '\u5c40\u90e8\u89c1\u8bc1 #10\u201313' in audit and 'port_a=1' in audit and '\u53cd\u63a8\u51fa\u6765\u7684' in audit
        assert '#6 \u7684' in audit and 'v_s_out_valid=1' in audit
        detail += ('. The fourth d24 original cover returned PROVED. Local ADD matches #10–13 in 3.38 seconds, peaking at 589,328,384 B, with no OOM. '
                   'The high bits of the VCD struct are x. port_a=1 at #7, #8, and #10 is inferred from the sole stall term at PC:169')
        latest = fourth
        latest_audit = FP_PRESERVE_MATRIX_CW_AUDIT
        next_action = 'Check the original-chip constraints on received/valid at #6 and on port_a. The fifth attempt is on hold'
        if not fourth_excluded:
            detail += '. Original-chip feasibility of received/valid at #6 and port_a still needs checking'
    if fourth_excluded:
        audit = FP_PRESERVE_WRITE_REDUCTION_AUDIT.read_text()
        assert '\u6700\u65e9\u5728 #10' in audit and '\u5728 #7\u201310 \u4e3a 0' in audit
        detail += ('. Opus ruled out original-chip feasibility of the fourth local trace. Reduction issued at #1 can first produce output at #10. '
                   'v_s_out_valid=1 and received=1 at #6 are premature. The execution stage has no MM_WO or vector element write source, '
                   'so port_a on the original chip is 0 at #7, #8, and #10. The complete original antecedent and consequent remain to be proved')
        latest_audit = FP_PRESERVE_WRITE_REDUCTION_AUDIT
        next_action = 'Retain both exclusion records and the static boundary mapping. The fifth attempt is on hold'
        work_status = 'Fourth local candidate ruled out. Whole-chip outcome pending'
        eta = 'Awaiting independent static boundary review and original-chip evidence'
    else:
        detail += '. Original-chip feasibility of the latest local candidate, the complete original antecedent, and the consequent remain to be proved'
    for op in ('add', 'sub', 'max', 'mul'):
        row = by_property[f'plena_isa_chip_fp_preserve.s_{op}_fp__chip_other_register']
        if row['verdict'] == 'pending':
            row['detail'] += detail
            row.update(work_status=work_status,
                       next_action=next_action,
                       eta_utc=eta, alternative_evidence=rel(latest_audit),
                       other_evidence=rel(latest))


def fp_prefix_proof_evidence():
    for label, pdr_run, properties in FP_LONG_PDR_CASES:
        for engine, run in (('Long PDR', pdr_run), ('k-induction (k≤24)', pdr_run.with_name('kind-k24'))):
            outcome = run / 'outcome.tsv'
            if not outcome.is_file():
                continue
            result, = rows(outcome)
            report = run / 'README.md'
            detail = f"The {label} projection's {engine} final was {result['final']} in {result['elapsed_s']} seconds"
            if result['detail'] and result['vcd'] == 'none':
                detail += f" ({result['detail']})"
            detail += f", cgroup peak {int(result['peak_bytes']):,} B, oom_kill={result['oom_kill']}"
            if result['vcd'] == 'none':
                detail += ', no VCD'
            if result['service_result'] == 'timeout' or 'timeout' in result['detail'].lower():
                detail += '. This round ended at the limit. Whole-chip outcome pending'
            elif result['final'] == 'proved':
                detail += '. Projection unreachability proved. Lifting awaits independent review. Whole-chip outcome pending'
            elif result['final'] == 'refuted':
                detail += '. Original-chip feasibility of the projection counterexample still needs review. Whole-chip outcome pending'
            yield properties, report, detail


def record_fp_prefix_proofs(by_property):
    for properties, report, detail in fp_prefix_proof_evidence():
        for name in properties:
            row = by_property[name]
            if row['verdict'] == 'pending':
                row['detail'] += '. ' + detail
                row['other_evidence'] = rel(report)

    results = rows(FP_GATED_PREFIX / 'results.tsv')
    finite = [result for result in results if result['engine'] == 'finite']
    assert len(finite) == 2 and all(result['final'] == 'REFUTED' and result['base'] == 'SAT' for result in finite)
    numerical = [name for name in by_property if name.startswith(FLOAT_BATCH + '.') and name != FLOAT_ZERO]
    preserve = [name for name in by_property if name.startswith('plena_isa_chip_fp_preserve.')]
    assert len(numerical) == len(preserve) == 9
    for name in numerical + preserve:
        row = by_property[name]
        if row['verdict'] == 'pending':
            row['detail'] += '. The gated projection is still reachable at d24. The old-bundle drain lemma does not hold. Awaiting decisions item 8'
            row.update(work_status='The old-bundle path in the original model has not been ruled out', next_action='Awaiting decisions item 8',
                       eta_utc='Awaiting item 8', other_evidence=rel(FP_GATED_PREFIX / 'README.md'))


def record_g1_programs(by_property):
    for op in ('add', 'lui'):
        run = G1_PROGRAMS / op / 'max-fp'
        result = run / 'result.txt'
        if not result.is_file():
            continue
        row = by_property[f'plena_isa_chip_int_preserve_g1.s_{op}_int__chip_other_register']
        if row['verdict'] != 'pending':
            continue
        assert 'c0 #144, c10 #154, c11 #155; GP reads gp1 at c3/c9, operation rd=gp3' in result.read_text(), result
        assert 'Verified 240 VCD rising-edge samples' in (run / 'verify-wave.py.log').read_text(), run
        row['detail'] += f'. The directed {op.upper()} program matches the whole-chip antecedent at #144–154 through the original fetch interface, writes gp3 at #151, and reads gp1 twice. Cycle-by-cycle VCD review passed'
        row['next_action'] = 'Split the writeback arbitration, forwarding, and same-address readback safety obligations. Prove infinite extension of the original-chip trigger separately'
        row['eta_utc'] = 'Awaiting first-round safety obligations and loop review'
        row['work_status'] = 'Finite whole-chip antecedent established. Safety and infinite extension remain to be proved'
        row['other_evidence'] = rel(result)
        row['waveform'] = rel(run / 'chosen.vcd')
        if G1_OBLIGATIONS_REPORT.is_file():
            control, = (G1_OBLIGATIONS / f'g1_{op}_control').glob('crisp-out/*/progress-*.tsv')
            read, = (G1_OBLIGATIONS / f'g1_{op}_read').glob('crisp-out/*/progress-*.tsv')
            control_event, = final_rows(control)
            read_event, = final_rows(read)
            assert (control_event['property'], control_event['status']) == (f'g1_{op}_control.writeback_isolation', 'proved'), control
            assert (read_event['property'], read_event['status'], read_event['detail']) == (
                f'g1_{op}_read.readback_isolation', 'unknown', 'proved; vacuity check timed out'
            ), read
            row['detail'] += '. Local word-level induction proved both writeback isolation and readback isolation. Crisp\'s antecedent certification for readback reached the limit at 44.001 seconds, with CLI and final unknown'
            row.update(
                next_action='Independently review cycle-by-cycle lifting of both obligations to the original event, then certify infinite extension of the directed trace on the original chip',
                eta_utc='Awaiting independent lifting review and a whole-chip loop', work_status='Local safety obligations proved. Lifting and the original-chip loop remain open',
                alternative_evidence=rel(G1_OBLIGATIONS_REPORT),
            )
            if G1_LIFT_AUDIT.is_file():
                assert '\u4e24\u9879\u65e0\u754c\u5b89\u5168\u6027\u7ec4\u5408\u63d0\u5347\u5747\u6210\u7acb\uff08SOUND\uff09' in G1_LIFT_AUDIT.read_text()
                row['detail'] += '. Independent review confirms both obligations use the same 24 cycle-by-cycle guards, with zero new assumptions. Safety lifts to the original chip'
                row.update(
                    next_action='Reuse STORE\'s shorter fetch layout, retain the original-chip cold reset, and certify a full-state back edge for this antecedent',
                    work_status='Whole-chip unbounded safety proved. Infinite extension of the antecedent pending',
                    alternative_evidence=rel(G1_LIFT_AUDIT),
                )
        if (FIRST_FILL_G1 / 'results.tsv').is_file():
            record_single_fill(row, FIRST_FILL_G1, op)


def record_single_fill(row, run, target):
    result, = (item for item in rows(run / 'results.tsv') if item['target'] == target)
    assert [result[key] for key in ('c0', 'c7_GP_write', 'c10', 'c11', 'stable_from', 'next_stable_sample')] == [
        '37', '44', '47', '48', '68', '69',
    ], result
    assert result['GP_write_rd'] == '3' and result['c5_gp_out_1_hex'] == result['c11_gp_out_1_hex'], result
    row['detail'] += (f". The single-event first block matches at #37–47. Actual gp3 write at #44 is 0x{result['GP_write_data_hex']}. "
                      'The consequent at #48 compares equal. #68→#69 is a candidate simulation back edge')
    row.update(next_action='Use the first-block program to prepare original-model full-state loop certification for #68→#69',
               other_evidence=rel(run / 'README.md'), waveform=rel(run / target / 'trace.vcd'))


def check_first_fill(target):
    event, = (record for record in rows(FIRST_FILL / 'prediction-vs-observation.tsv') if record['target'] == target)
    assert (event['matched_c0'], event['matched_c11'], event['result']) == ('37', '48', 'consequent_equal'), event


def record_sub_obligations(by_property):
    report = SUB_OBLIGATIONS / 'README.md'
    row = by_property['plena_isa_chip_int_preserve_g2.s_sub_int__chip_other_register']
    if row['verdict'] != 'pending' or not report.is_file():
        return
    control, = (SUB_OBLIGATIONS / 'control').glob('crisp-out/*/progress-*.tsv')
    read, = (SUB_OBLIGATIONS / 'read').glob('crisp-out/*/progress-*.tsv')
    control_event, = final_rows(control)
    read_event, = final_rows(read)
    assert (control_event['property'], control_event['status']) == ('g2_sub_control.writeback_isolation', 'proved')
    assert (read_event['property'], read_event['status'], read_event['detail']) == (
        'g2_sub_read.readback_isolation', 'unknown', 'proved; vacuity check timed out',
    )
    row['detail'] += '. Local writeback isolation was proved in 0.172 seconds, and readback safety was also proved. Local antecedent certification reached the limit at 54.001 seconds, with readback final unknown'
    row.update(work_status='Local safety obligations proved. Lifting and the original-chip loop remain open', eta_utc='Awaiting independent lifting review, a directed original-chip trigger, and extension',
               next_action='Independently compare the 24 guards for the same original event. Reuse the G1 program fixture to obtain a complete whole-chip SUB antecedent',
               alternative_evidence=rel(report), other_evidence=rel(read))
    if (SUB_PROGRAM / 'window.tsv').is_file():
        window = {sample['relative_sample']: sample for sample in rows(SUB_PROGRAM / 'window.tsv')}
        assert [sample['sample'] for sample in window.values()] == [str(i) for i in range(144, 156)]
        assert (window['c7']['gp_reg_wen'], window['c7']['gp_reg_waddr'], window['c7']['gp_reg_wdata']) == ('1', '3', '0')
        assert window['c5']['gp_out_1'] == window['c11']['gp_out_1'] == '00000091'
        row['detail'] += '. Original-chip simulation matches the complete antecedent at #144–154, writes gp3=0 at #151, and reads 0x91 at both #149/#155. #175→#176 is a candidate simulation back edge'
        row.update(eta_utc='Awaiting independent lifting review and original-model extension',
                   next_action='Independently review lifting of local safety and check whether a shorter prefix can certify an original-model loop',
                   other_evidence=rel(SUB_PROGRAM / 'README.md'), waveform=rel(SUB_PROGRAM / 'sub.vcd'))
    if SUB_LIFT_AUDIT.is_file():
        assert '\u65e0\u754c\u5b89\u5168\u6027\u7ec4\u5408\u63d0\u5347\u6210\u7acb\uff08SOUND\uff0c0 \u7f3a\u53e3\uff09' in SUB_LIFT_AUDIT.read_text()
        row['detail'] += '. Independent review confirms both local safety results lift to the original chip. All 24 guards agree cycle by cycle'
        row.update(work_status='Whole-chip unbounded safety proved. Infinite extension of the antecedent pending', alternative_evidence=rel(SUB_LIFT_AUDIT),
                   next_action='Check the original-chip trigger and full-state closure on the original model')
    if (FIRST_FILL / 'prediction-vs-observation.tsv').is_file():
        check_first_fill('sub')
        row['detail'] += '. The old first-block three-instruction sequence also matches at #37–47. Readback at #48 is equal. #100→#101 is a candidate back edge in the simulated old layout'
        row.update(next_action='Verify the short program tail and prepare original-model full-state closure', other_evidence=rel(FIRST_FILL / 'README.md'))
    if (FIRST_FILL_G2 / 'results.tsv').is_file():
        record_single_fill(row, FIRST_FILL_G2, 'sub')
    if FIRST_FILL_STORE_SUB_AUDIT.is_file():
        row['detail'] += '. Neon independently reviewed the finite antecedent for SUB in the old sequence. #68→#69 is the simulation back-edge candidate for the single-event layout'
        row['other_evidence'] = rel(FIRST_FILL_STORE_SUB_AUDIT)


def record_addi_first_fill(by_property):
    row = by_property['plena_isa_chip_int_preserve_g2.s_addi_int__chip_other_register']
    if row['verdict'] != 'pending' or not (FIRST_FILL_G2 / 'results.tsv').is_file():
        return
    record_single_fill(row, FIRST_FILL_G2, 'addi')
    row.update(work_status='Finite original-chip antecedent proved. Safety and infinite extension remain to be proved',
               next_action='Verify original ADDI writeback and readback safety obligations. Certify strict extension of the first block on the original model separately')
    report = ADDI_OBLIGATIONS / 'README.md'
    if report.is_file():
        control, = (ADDI_OBLIGATIONS / 'control').glob('crisp-out/*/progress-*.tsv')
        read, = (ADDI_OBLIGATIONS / 'read').glob('crisp-out/*/progress-*.tsv')
        control_event, = final_rows(control)
        read_event, = final_rows(read)
        assert (control_event['property'], control_event['status']) == ('g2_addi_control.writeback_isolation', 'proved')
        assert (read_event['property'], read_event['status'], read_event['detail']) == (
            'g2_addi_read.readback_isolation', 'unknown', 'proved; vacuity check timed out',
        )
        row['detail'] += ('. Local main safety is proved for both obligations. Writeback final proved. Local readback antecedent certification reached the limit at 114.001 seconds, final unknown. '
                          'Serial time 114.198 seconds, peak 189.03 MiB')
        row.update(work_status='Local safety obligations proved. Lifting and the original-chip loop remain open', eta_utc='Awaiting independent lifting review and strict first-block extension',
                   next_action='Independently review cycle-by-cycle lifting of the local obligations and certify the original-model back edge for the first-block inputs',
                   alternative_evidence=rel(report))
        if ADDI_LIFT_AUDIT.is_file():
            audit = ADDI_LIFT_AUDIT.read_text()
            assert '\u65e0\u754c\u5b89\u5168\u6027\u7ec4\u5408\u63d0\u5347\u6210\u7acb\uff08SOUND\uff0c0 \u7f3a\u53e3\uff09' in audit and '24 \u9879' in audit
            row['detail'] += '. Neon\'s independent review confirms the 24 cycle-by-cycle handoff facts lift to whole-chip unbounded safety. Strict infinite extension on the original model remains to be proved'
            row.update(work_status='Whole-chip unbounded safety proved. Infinite extension of the antecedent pending', eta_utc='Awaiting strict first-block extension',
                       next_action='Certify strict extension on the original model for the triggered first-block antecedent', alternative_evidence=rel(ADDI_LIFT_AUDIT))
        if ADDI_OPUS_AUDIT.is_file():
            audit = ADDI_OPUS_AUDIT.read_text()
            assert '\u5728 VCD \u4e0a\u72ec\u7acb\u91cd\u91c7\u6837' in audit and '#37\u2013#47 \u547d\u4e2d\u524d\u4ef6' in audit
            row['detail'] += '. Opus independently resampled the complete original-chip antecedent match at #37–47 and the consequent holding at #48'
            row['other_evidence'] = rel(ADDI_OPUS_AUDIT)


def record_loop_obligations(by_property, target, run):
    row = by_property[f'plena_isa_chip_int_preserve_g2.c_{target}__chip_other_register']
    report = run / 'README.md'
    if row['verdict'] != 'pending' or not report.is_file():
        return
    control, = (run / 'control').glob('crisp-out/*/progress-*.tsv')
    read, = (run / 'read').glob('crisp-out/*/progress-*.tsv')
    control_event, = final_rows(control)
    read_event, = final_rows(read)
    assert (control_event['property'], control_event['status']) == (f'g2_{target}_control.writeback_isolation', 'proved')
    assert (read_event['property'], read_event['status'], read_event['detail']) == (
        f'g2_{target}_read.readback_isolation', 'unknown', 'proved; vacuity check timed out',
    )
    row['detail'] += '. Both local main safety results are proved. Writeback final is proved. Local readback antecedent certification reached the limit at 119 seconds, final unknown'
    row.update(work_status='Local safety obligations proved. Lifting and the original-chip loop remain open', alternative_evidence=rel(report))
    if target == 'loop_start':
        record_single_fill(row, FIRST_FILL_LOOP_START, 'loop-start')
        row.update(eta_utc='Awaiting independent lifting review and strict first-block extension',
                   next_action='Independently review cycle-by-cycle lifting of the writeback and same-address readback obligations and certify the original-model back edge')
        if LOOP_START_LIFT_AUDIT.is_file():
            audit = LOOP_START_LIFT_AUDIT.read_text()
            assert '\u4e24\u9879\u5c40\u90e8\u4e49\u52a1\u53ef\u4ee5\u7ec4\u5408\u63d0\u5347\u4e3a\u6574\u7247\u65e0\u754c\u5b89\u5168\u7ed3\u8bba' in audit and '24 \u9879\u4ea4\u63a5\u4e8b\u5b9e' in audit
            assert '119.001 s' in audit
            row['detail'] = row['detail'].replace('Local antecedent certification reached the limit at 119 seconds', 'Local antecedent certification reached the limit at 119.001 seconds')
            row['detail'] += '. Opus\'s independent review confirms the 24 cycle-by-cycle handoff facts lift to whole-chip unbounded safety. Strict infinite original-model extension remains to be proved'
            row.update(work_status='Whole-chip unbounded safety proved. Infinite extension of the antecedent pending', eta_utc='Awaiting strict first-block extension',
                       next_action='Certify strict extension on the original model for the triggered first-block antecedent',
                       alternative_evidence=rel(LOOP_START_LIFT_AUDIT))
    else:
        row.update(eta_utc='Awaiting independent lifting review, a directed whole-chip antecedent, and strict extension',
                   next_action='Independently review the lift and replay the original loop exit and both PASS operations in a directed window')
        results = FIRST_FILL_LOOP_END / 'results.tsv'
        if results.is_file():
            sample, = rows(results)
            assert tuple(sample[key] for key in ('target', 'c3_PASS1', 'c5_LOOP_DEC', 'c7_GP_write',
                                                'required_c9_PASS2', 'observed_PASS2', 'complete_original_hits')) == (
                'loop-end', '57', '59', '61', '63', '67', '0',
            )
            row['detail'] += ('. One directed original-chip replay exits the loop, with the first PASS at #57, LOOP_DEC at #59, and gp3 write at #61. '
                              'FP stall moves the second PASS from the required #63 to #67. The complete antecedent matched 0 times, so there is no original consequent verdict')
            row.update(other_evidence=rel(FIRST_FILL_LOOP_END / 'README.md'),
                       next_action='Retain the tested layout, statically check whether the second PASS can align with original c9, then schedule replay')
        if LOOP_END_LIFT_AUDIT.is_file():
            audit = LOOP_END_LIFT_AUDIT.read_text()
            assert '\u4e24\u9879\u5c40\u90e8\u4e49\u52a1\u53ef\u4ee5\u72ec\u7acb\u63d0\u5347\u5230\u6574\u7247\u65e0\u754c\u5b89\u5168' in audit
            assert '119.001 s' in audit and 'complete_original_hits=0' in audit
            row['detail'] = row['detail'].replace('Local antecedent certification reached the limit at 119 seconds', 'Local antecedent certification reached the limit at 119.001 seconds')
            row['detail'] += '. Opus\'s independent review confirms the 24 cycle-by-cycle handoff facts lift to whole-chip unbounded safety. Original-chip triggering and strict extension remain to be proved'
            row.update(work_status='Whole-chip unbounded safety proved. Original-chip antecedent and infinite extension remain open',
                       eta_utc='Awaiting review of the new layout cycle by cycle, original-chip triggering, and strict extension', alternative_evidence=rel(LOOP_END_LIFT_AUDIT),
                       next_action='Check the new layout cycle by cycle, then schedule one short simulation')
        if (FIRST_FILL_LOOP_END_A / 'results.tsv').is_file():
            observed, = rows(FIRST_FILL_LOOP_END_A / 'results.tsv')
            assert tuple(observed[key] for key in ('complete_original_hits', 'stall_59_62', 'op_at_63',
                                                  'gp_write_addr_at_61')) == ('0', '1,1,1,1', '0', '3'), observed
            row['detail'] += ('. Candidate A changes only instruction D at #10. #47 becomes PASS. The stalls at #59–62 remain, and #63 is still idle. '
                              'The complete antecedent matches 0 times. Opus checked that word[7] dispatches twice at #48/#55, with FP exe tag=9 and determine tag=8 at #59')
            row.update(next_action='Retain both short replays and the repeated-dispatch evidence. Further layout replays are paused',
                       eta_utc='Awaiting original-chip antecedent reachability and strict extension evidence',
                       other_evidence=rel(FIRST_FILL_LOOP_END_A / 'README.md'),
                       waveform=rel(FIRST_FILL_LOOP_END_A / 'loop-end/trace.vcd'))


def record_mul_obligations(by_property):
    row = by_property['plena_isa_chip_int_preserve_g2.s_mul_int__chip_other_register']
    report = MUL_OBLIGATIONS / 'README.md'
    if row['verdict'] != 'pending' or not report.is_file():
        return
    control, = (MUL_OBLIGATIONS / 'control').glob('crisp-out/*/progress-*.tsv')
    read, = (MUL_OBLIGATIONS / 'read').glob('crisp-out/*/progress-*.tsv')
    control_event, = final_rows(control)
    read_event, = final_rows(read)
    assert (control_event['property'], control_event['status']) == ('g2_mul_control.writeback_isolation', 'proved')
    assert (read_event['property'], read_event['status'], read_event['detail']) == (
        'g2_mul_read.readback_isolation', 'unknown', 'proved; vacuity check timed out',
    )
    assert '119.001 s  proved; vacuity check timed out' in (MUL_OBLIGATIONS / 'read/stdout').read_text()
    row['detail'] += ('. Local writeback isolation final proved, readback main safety proved, and local antecedent certification reached the limit at 119.001 seconds. '
                      'Readback final unknown. The 25 cycle-by-cycle handoff facts were sent for independent review')
    row.update(work_status='Local safety obligations proved. Lifting and the original-chip loop remain open', alternative_evidence=rel(report),
               other_evidence=rel(read), eta_utc='Awaiting independent lifting review, the original-chip antecedent, and strict extension',
               next_action='Independently review the 25 cycle-by-cycle handoff facts, obtain the complete MUL antecedent in the original chip\'s first block, and certify a back edge separately')
    if (FIRST_FILL_MUL / 'results.tsv').is_file():
        record_single_fill(row, FIRST_FILL_MUL, 'mul')
    if MUL_LIFT_AUDIT.is_file():
        row['detail'] = row['detail'].replace('The 25 cycle-by-cycle handoff facts were sent for independent review', 'The 25 cycle-by-cycle handoff facts lift after independent review')
        row['detail'] += '. Whole-chip unbounded safety proved. Strict infinite original-model extension remains to be proved'
        row.update(work_status='Whole-chip unbounded safety proved. Infinite extension of the antecedent pending',
                   alternative_evidence=rel(MUL_LIFT_AUDIT), other_evidence=rel(read),
                   next_action='Retain the finite original-chip trigger and both safety obligations. Strict infinite original-model extension remains to be proved')


def record_shared_rst_lasso(by_property):
    summary = RST_LASSO / 'SUMMARY.txt'
    if not summary.is_file():
        return
    log = (RST_LASSO / 'stdout.log').read_text()
    assert 'pm_rst_never: witness loop 0 -> 1 (equal endpoints), bad frame 0' in log
    assert 'u_ant_probe.rst: REFUTED' in log
    waveform, = RST_LASSO_RUN.glob('*counterexample.vcd')
    prefix = 'plena_kinds_chip_l1_spec.'
    pm = by_property[prefix + 'pm_prefetch_valid_reset']
    proof = PM_CONE_ARCHIVE / 'progress-yhFYsE.tsv'
    result, = final_rows(proof)
    assert (result['property'], result['status']) == ('pm_reset_cone.pm_prefetch_valid_reset', 'proved'), result
    pm.update(
        engine='Crisp / EBMC new IC3/PDR · hand-projected cone and independent wiring review',
        wall_s='0.03', peak_kib='17608', resource_scope='Hand-projected cone, GNU time maximum RSS',
        crisp_sha='094d7e4d49b16ba86e5576db41f7bc560b1942aa',
        ebmc_sha='83e914af6d26da76b84559d1665cede1efc44e99', evidence=rel(proof),
        alternative_evidence=rel(PM_CONE_REPORT),
        detail='PDR proved safety on the hand-projected cone, and independent wiring review confirms it lifts to the original chip. The #55 short trial on the original u_dut remains unknown under the 8 GiB cap',
    )
    for name in ('pm_prefetch_valid_reset', 'pv_ele_a_reset', 'pm_scale_d_ready_reset'):
        row = by_property[prefix + name]
        if row is not pm:
            assert row['crisp_sha'] == CRISP_40 and any(
                event['property'] == row['property'] and event['status'] == 'proved'
                for event in final_rows(ROOT / row['evidence'])
            ), row
            row['detail'] = row['detail'].removesuffix('. Infinite extension of the original whole-chip rst antecedent remains to be proved')
        row['detail'] += '. rst triggers at #0 on the same original chip with no explicit reset and zero assumptions. Native strict full-state closure #0→#1 (25.052 seconds, cgroup peak 1154.57 MiB)'
        row.update(verdict='proved', depth='', other_evidence=rel(summary), waveform=rel(waveform),
                   next_action='Retain the safety proof, wiring review, and strict original-chip loop evidence', eta_utc='Settled', work_status='Whole-chip unbounded proof complete')
    pv = by_property[prefix + 'pv_prefetch_valid_reset']
    if pv['verdict'] == 'pending':
        pv['detail'] += '. The same wrapper and antecedent have a strict original-chip loop #0→#1. Whole-chip unbounded safety remains to be proved'
        pv.update(alternative_evidence=rel(summary), waveform=rel(waveform),
                  next_action='Check whether the vector prefetch reset cone projection lifts and obtain an unbounded safety proof',
                  eta_utc='Awaiting reset-cone wiring and proof', work_status='Original-chip antecedent loop proved. Unbounded safety remains to be proved')
        if PV_CONE_REPORT.is_file():
            journal, = PV_CONE_RUN.glob('crisp-out/*/progress-*.tsv')
            event, = final_rows(journal)
            assert (event['property'], event['status']) == ('pv_reset_cone.pv_prefetch_valid_reset', 'proved'), event
            pv['detail'] = pv['detail'].removesuffix(', whole-chip unbounded safety remains to be proved')
            pv['detail'] += '. PDR proved cut-point safety for three original register_slice instances, original precision selection, and join2 in 0.03 seconds at 17,640 KiB'
            pv.update(alternative_evidence=rel(PV_CONE_REPORT), other_evidence=rel(summary),
                      next_action='Review the actual cut points and reviewed original-interface mapping. Record the result after confirming the lift',
                      eta_utc='Awaiting verification of actual cut points', work_status='Original-chip loop and cut-point PDR proved. Lifting review pending')
            if PV_CONE_AUDIT.is_file() and '\u53ef\u65e0\u6761\u4ef6\u63d0\u5347\uff08SOUND\uff0c\u65e0\u7f3a\u9879\uff09' in PV_CONE_AUDIT.read_text():
                resource = dict(line.split('=', 1) for line in (PV_CONE_RUN / 'cone.time').read_text().splitlines())
                versions = dict(line.split('=', 1) for line in (PV_CONE_RUN / 'VERSIONS.txt').read_text().splitlines()
                                if line.startswith(('crisp_head=', 'hw_cbmc=')))
                assert resource['exit'] == '0' and not (PV_CONE_RUN / 'cone.stderr').stat().st_size
                pv['detail'] = ('Cut-point PDR proved the original three buffers, precision selection, and join2. Independent literal review confirms unconditional lifting to the original whole chip. '
                                'The same model with no explicit reset and zero assumptions triggers rst at #0, with a strict full-state back edge #0→#1')
                pv.update(
                    verdict='proved', depth='', engine='Crisp / EBMC new IC3/PDR · hand-projected cone and independent wiring review',
                    wall_s=resource['wall_s'], peak_kib=resource['maxrss_kib'],
                    resource_scope='Hand-projected cone, GNU time maximum RSS',
                    crisp_sha=versions['crisp_head'], ebmc_sha=versions['hw_cbmc'], evidence=rel(journal),
                    next_action='Retain the cut-point proof, wiring review, and strict original-chip loop evidence', eta_utc='Settled', work_status='Whole-chip unbounded proof complete',
                )


def record_exp_repeat_release(by_property):
    if not EXP_REPEAT_REPORT.is_file():
        return
    report = EXP_REPEAT_REPORT.read_text()
    if '01f535662700fa1351b5ba0155b1280aaed805d7' not in report:
        return
    for name in ('plena_isa_chip_fp.s_exp_fp__chip_result', 'plena_isa_chip_fp_preserve.s_exp_fp__chip_other_register'):
        row = by_property[name]
        if row['verdict'] != 'pending':
            continue
        row['detail'] += '. The acceptance build for EBMC Spec 12 release 01f53566 passes the original syntax rejection point. The unchanged local run reaches the Spot limit at 119.01 seconds without entering IC3'
        row.update(work_status='EBMC conversion passed. Spot reached its time limit', alternative_evidence=rel(EXP_REPEAT_REPORT),
                   next_action='Check register writeback control and the SFU data cut separately. EBMC to locate where Spot conversion spends time', eta_utc='Awaiting local obligation checks')
        case = 'preserve' if name.endswith('other_register') else 'result'
        stage = EXP_SPOT_WINDOW / case / 'stage.txt'
        if stage.is_file() and 'property_check_started=1 result_line=0' in stage.read_text():
            assert stage.with_name('rc').read_text().strip() == '124'
            row['detail'] += '. The Spec 14 prototype reached new IC3 with no property verdict within the original 119-second limit'
            row.update(work_status='The Spec 14 prototype reached IC3. Local verdict pending', other_evidence=rel(stage))
        if EXP_SPOT_RELEASE.is_file() and '2d274b5a8e73f36e9ea99b533ff9fd7f840c2fc9' in EXP_SPOT_RELEASE.read_text():
            row['detail'] += '. Spec 14 shipped as 2d274b5a. The source tree matches the accepted head. Schedule the Crisp gitlink'
            row['other_evidence'] = rel(EXP_SPOT_RELEASE)
    row = by_property['plena_isa_chip_fp_preserve.s_exp_fp__chip_other_register']
    if row['verdict'] == 'pending' and FP_EXP_ISOLATION_REPORT.is_file():
        control, = (FP_EXP_ISOLATION_RUN / 'fp_exp_control').glob('crisp-out/*/progress-*.tsv')
        read, = (FP_EXP_ISOLATION_RUN / 'fp_exp_read').glob('crisp-out/*/progress-*.tsv')
        c, = final_rows(control)
        r, = final_rows(read)
        assert (c['property'], c['status'], c['detail']) == (
            'fp_exp_control.check_control', 'unknown', 'k-induction inconclusive at depth 32'
        ), c
        assert (r['property'], r['status']) == ('fp_exp_read.check_read', 'proved'), r
        row['detail'] += '. Writeback isolation for the original match monitor did not converge at kind d32 in 0.335 seconds. Original RF readback under the same isolation guard proved in 0.589 seconds'
        row.update(next_action='Split the control obligation by the original reset and ALU/SFU/LOAD arbitration. Find the first induction gap',
                   work_status='Conditional local readback proved. Writeback isolation and the original-chip antecedent remain open', alternative_evidence=rel(FP_EXP_ISOLATION_REPORT))
        if FP_EXP_INDUCTION_REPORT.is_file():
            grouped, = (FP_EXP_INDUCTION_RUN / 'fp_exp_grouped').glob('crisp-out/*/progress-*.tsv')
            results = list(final_rows(grouped))
            assert len(results) == 8 and all(item['status'] == 'passed' for item in results), grouped
            row['detail'] += '. The induction superset lets an old SFU write the read address at c0. Replay with real reset writes fpd only at c21. Eight groups at the control cut passed at d64 in 1.845 seconds at 75.3 MiB'
            row.update(next_action='Check whether c0 write-through preserves the value. Narrow the required writeback interval or add a reachable-state invariant for old in-flight computations',
                       alternative_evidence=rel(FP_EXP_INDUCTION_REPORT))
        if FP_EXP_MIN_REPORT.is_file():
            journal, = FP_EXP_MIN_RUN.glob('crisp-out/*/progress-*.tsv')
            assert not final_rows(journal) and (FP_EXP_MIN_RUN / 'returncode.txt').read_text().strip() == '3', journal
            assert re.search(r'fp_exp_minimum\.check_control\s+unknown\s+28\.002 s\s+timeout', (FP_EXP_MIN_RUN / 'stdout').read_text())
            row['detail'] += ('. Cycle-by-cycle review permits same-address write-through at c0. The first sample at c2 already sees the post-write value. Same-address isolation at c1–c23, original forwarding, and the c21 write address imply the readback equality. '
                              'PDR on this control projection reached the limit at 28.002 seconds without OOM. The original whole chip remains to be proved')
            row.update(next_action='Retain the conditional proof of the original readback equality and await smaller control evidence and the original-chip antecedent. The existing PDR will remain closed',
                       alternative_evidence=rel(FP_EXP_MIN_REPORT))
        if FP_EXP_C21.is_file():
            assert 'unknown  55.007 s  timeout after 55 s' in FP_EXP_C21.read_text()
            row['detail'] += '. Local PDR proved the old SFU/ALU drain in 4.225 seconds. Separate c21 destination isolation PDR reached the limit at 55.007 seconds, peaking at 113,405,952 B'
            row.update(next_action='Retain the old-producer drain lemma and cycle-by-cycle c21 derivation. Review combined lifting and the original-chip antecedent later',
                       alternative_evidence=rel(FP_EXP_DECOMPOSITION), other_evidence=rel(FP_EXP_C21))


def record_pwrite_lasso(by_property):
    summary = PWRITE_LASSO / 'SUMMARY.txt'
    if not summary.is_file():
        return
    log = (PWRITE_LASSO / 'stdout.log').read_text()
    assert 'pwrite_ready_never: witness loop 0 -> 1 (equal endpoints), bad frame 0' in log
    assert 'u_ant_probe.hbm_ready_to_write: REFUTED' in log
    waveform, = PWRITE_LASSO_RUN.glob('*counterexample.vcd')
    row = by_property['plena_kinds_chip_l1_spec.pwrite_ready_scale']
    assert row['crisp_sha'] == CRISP_40 and any(
        event['property'] == row['property'] and event['status'] == 'proved'
        for event in final_rows(ROOT / row['evidence'])
    ), row
    row['detail'] = row['detail'].removesuffix('. Infinite extension of the original whole-chip antecedent u_dut.hbm_ready_to_write remains to be proved')
    row['detail'] += ('. hbm_ready_to_write is 1 at #0 in the original wrapper with no explicit reset and zero assumptions. '
                      'Strict full-state back edge #0→#1 (68.851 seconds, cgroup peak 1382.04 MiB)')
    row.update(verdict='proved', depth='', other_evidence=rel(summary), waveform=rel(waveform),
               next_action='Retain the local safety proof, independent wiring review, and strict original-chip loop evidence',
               eta_utc='Settled', work_status='Whole-chip unbounded proof complete')


def record_ext_r8_evidence(by_property):
    summary = EXT_R8_LASSO / 'SUMMARY.txt'
    if summary.is_file():
        log = (EXT_R8_LASSO / 'stdout.log').read_text()
        assert 'ext_r8_avalid_never: witness loop 0 -> 1 (equal endpoints), bad frame 0' in log
        assert any('ext_r8_no_unsolicited_first' in line and line.endswith(': ASSUMED') for line in log.splitlines())
        assert any('ext_r8_avalid_never]' in line and line.endswith(': REFUTED') for line in log.splitlines())
        waveform, = EXT_R8_LASSO_RUN.glob('*counterexample.vcd')
        row = by_property['ext_20260801_spec.ext_r8_ready_when_requesting']
        assert row['crisp_sha'] == CRISP_40 and any(
            event['property'] == row['property'] and event['status'] == 'proved'
            for event in final_rows(ROOT / row['evidence'])
        ), row
        row['detail'] = row['detail'].removesuffix('. Infinite extension of the original whole-chip antecedent !rst && instr_mem_tl_a_valid_o remains to be proved')
        row['detail'] += ('. The original chip retains the sole assumption ext_r8_no_unsolicited_first. At #0 reset is inactive and A valid is 1. '
                          'Strict full-state back edge #0→#1 (46.143 seconds, cgroup peak 1357.41 MiB)')
        row.update(verdict='proved', depth='', other_evidence=rel(summary), waveform=rel(waveform),
                   next_action='Retain the local safety proof, independent wiring review, and strict original-chip loop evidence',
                   eta_utc='Settled', work_status='Whole-chip unbounded proof complete')

    if EXT_ATOMIC_REPORT.is_file():
        row = by_property['ext_20260801_spec.ext_r8_accept_atomic']
        if row['verdict'] != 'pending':
            return
        proof, = EXT_ATOMIC_PROOF.glob('crisp-out/*/progress-*.tsv')
        event, = final_rows(proof)
        assert (event['property'], event['status']) == ('ext_r8_atomic_cut.ext_r8_accept_atomic', 'proved'), event
        row['detail'] += ('. Free-port PDR proved unbounded safety of the original same-cycle SVA. A ready is 0 on the Ext request loop. '
                          'Prove the handshake antecedent separately. First try a quiet back edge after one handshake')
        row.update(next_action='Retain the sole original assumption and certify one accepted handshake and the full-state back edge after it',
                   work_status='Whole-chip unbounded safety proved. Infinite extension of the antecedent pending', alternative_evidence=rel(EXT_ATOMIC_REPORT))
        if EXT_ATOMIC_TIMEOUT.is_file():
            assert 'FINITE `#0` TRIGGER `SAT`, LASSO CERTIFICATION `TIMEOUT` AT `90 s`' in EXT_ATOMIC_TIMEOUT.read_text()
            row['detail'] += '. BMC reports SAT for the complete handshake antecedent at #0 with the sole assumption retained. The strict 3-frame back edge reached the Yices limit at 90.265 seconds and 1830.95 MiB, with no VCD'
            row.update(next_action='Retain the finite original-model trigger and first assess strict certification of a single fixed candidate back edge after the prefix',
                       other_evidence=rel(EXT_ATOMIC_TIMEOUT))
        if EXT_ATOMIC_LOOP1_TIMEOUT.is_file():
            text = EXT_ATOMIC_LOOP1_TIMEOUT.read_text()
            assert 'NOT CERTIFIED' in text and '90.244 s' in text
            row['detail'] += '. The one-line specialization fixing only #1→#2 reached the Yices limit at 90.244 seconds and 657.93 MiB, with no solver output'
            row.update(next_action='Select the original Ext property alone for official BMC d2 with its sole original assumption. Check the handshake antecedent and verdict at the same bound',
                       other_evidence=rel(EXT_ATOMIC_LOOP1_TIMEOUT))
        record_pr57_bounded(
            row, EXT_ATOMIC_BMC, 2,
            'The official same-bound check with the complete original RTL, no explicit reset, and the sole original assume passed nonvacuously. The independent d20 original assertion has no counterexample. The d20 antecedent query timed out. '
            'Same-cycle unbounded safety proved. Two attempts to certify infinite original-chip extension timed out. ',
        )


def spec13_timeout(run):
    exit_code = run / 'solve.rc'
    if not exit_code.is_file() or exit_code.read_text().strip() != '124':
        return ''
    wall, _, status = (run / 'solve.time').read_text().splitlines()[-1].split()
    assert status == '124'
    peak = int((run / 'solve.memory.peak').read_text()) / (1 << 30)
    return f'The official query reached the limit at {wall} seconds (exit 124), with a cgroup peak of {peak:.2f} GiB and no property verdict'


def record_spec13_vector_exp(by_property):
    run = VECTOR_SPEC13_EXP
    if not (run / 'parse.rc').is_file():
        return
    assert (run / 'export.rc').read_text().strip() == (run / 'parse.rc').read_text().strip() == '0'
    assert (run / 'export.audit').read_text().split() == ['quantifier_lines', '0', 'check_sat', '1']
    assert 'spec13-parse-complete' in (run / 'parse.log').read_text()
    solve = run / 'solve.log'
    if not solve.is_file() or 'Solving with SMT2 QF_AUFBV using Yices' not in solve.read_text():
        return
    export_wall, export_peak, _ = (run / 'export.time').read_text().split()
    parse_wall, parse_peak, _ = (run / 'parse.time').read_text().split()
    row = by_property[VECTOR_EXP]
    if row['verdict'] == 'pending':
        timeout = spec13_timeout(run)
        row['detail'] += (f'. The pinned f3b352c9 unchanged d27 export contains zero quantifiers and took {export_wall} seconds/{export_peak} KiB. '
                          f'Yices parsed it independently in {parse_wall} seconds/{parse_peak} KiB. '
                          + (timeout or 'The official query reached Yices solving. Property verdict pending'))
        row.update(next_action=('Retain d27 timeout evidence, finish SUM/MAX first, then assess the local safety obligations' if timeout
                                else 'Retain the official d27 solver timeout and check original-assertion and original-model antecedent evidence separately'),
                   work_status=('Yices reached the limit. Original property pending' if timeout else 'Quantifier parsing unblocked. Official solver verdict awaits acceptance'),
                   other_evidence=rel(run / 'solve.time' if timeout else solve),
                   alternative_evidence=rel(run / 'export.audit'))
        if VECTOR_SPEC13_GATE.is_file():
            gate = VECTOR_SPEC13_GATE.read_text()
            if 'All tests passed (4760 assertions in 118 test cases)' in gate:
                row['detail'] += '. The candidate passed 118 gate cases covering 4,760 assertions. The two existing CVC5 timeouts match the parent after removing the version line'


def record_vector_exp_g5(by_property):
    row = by_property[VECTOR_EXP]
    replay = VECTOR_EXP_G5 / 'replay.tsv'
    if row['verdict'] != 'pending' or not replay.is_file():
        return
    journal, = VECTOR_EXP_G5.glob('crisp-out/*/progress-*.tsv')
    event, = final_rows(journal)
    assert (event['property'], event['status']) == ('vector_exp_leaf_check.compare_g5', 'refuted')
    assert (VECTOR_EXP_G5 / event['detail']).is_file()
    samples = {sample['tick']: sample for sample in rows(replay)}
    assert [samples[tick]['a_hex'] for tick in ('1', '2', '3')] == ['590', '432', '498']
    assert [samples['17'][key] for key in ('result_valid', 'result_hex', 'reference_hex')] == ['1', '5fe', '3df']
    row['detail'] += '. G5 single-lane word-level BMC at depth 17 reported a local counterexample in 9.683 seconds. At cycle 17, valid=1, actual 0x5fe, reference 0x3df'
    row.update(work_status='Local counterexample reproduced. Original-chip witness remains to be established',
               next_action='Check the three cycles of lane data and original sampling window under legal whole-chip inputs. Prepare a directed replay',
               eta_utc='Awaiting original-chip wiring mapping and directed replay', alternative_evidence=rel(VECTOR_EXP_CUT_REPORT))


def vector_exp_top_replays():
    if not VECTOR_EXP_TOP_RESULTS.is_file():
        return []
    attempts = list(rows(VECTOR_EXP_TOP_RESULTS))
    assert [r['run'] for r in attempts] == ['first', 'exact_g5']
    assert [r['lane0_a'] for r in attempts] == ['590/590/432', '590/432/498']
    for attempt in attempts:
        assert [attempt[k] for k in ('command', 'packet', 'write_sample', 'write_req', 'compare')] == [
            '69', '71', '92', '1', '94',
        ]
        assert all(re.fullmatch('[0-9a-f]{24}', attempt[k]) for k in ('actual', 'reference'))
        expected = 'finite_mismatch' if attempt['actual'] != attempt['reference'] else 'finite_match'
        assert attempt['status'] == expected
    assert attempts[0]['status'] == 'finite_mismatch'
    return attempts


def vector_exp_top_detail(attempts):
    results = []

    def vector_value(word):
        return ' are all 0x' + word[:3] if word == word[:3] * 8 else ' is 0x' + word

    for label, attempt in zip(('First run', 'Exact G5 rerun'), attempts):
        actual, reference = (vector_value(attempt[k]) for k in ('actual', 'reference'))
        results.append(f"{label} A={attempt['lane0_a']}, actual{actual}, original reference{reference}")
    return ('Both directed simulations on the frozen original chip match the original antecedent. Command at #69, operands at #71, quiet #72–#93, write request at #92, comparison at #94. '
            + '. '.join(results) + '.')


def record_vector_exp_top(by_property, choices):
    row = by_property[VECTOR_EXP]
    attempts = vector_exp_top_replays()
    if row['verdict'] != 'pending' or not attempts:
        return
    finite = vector_exp_top_detail(attempts)
    waveform = VECTOR_EXP_TOP_EXACT / 'replay.vcd'
    if choices.get('6') == 'a':
        assert all(attempt['status'] == 'finite_mismatch' for attempt in attempts)
        assert '\u539f\u6027\u8d28\u6709\u9650\u5931\u914d\u786e\u8ba4' in VECTOR_EXP_TOP_AUDIT.read_text()
        sim_wall = re.search(r'walltime ([\d.]+) s', (VECTOR_EXP_TOP_EXACT / 'sim.log').read_text())[1]
        peak = int((VECTOR_EXP_TOP_EXACT / 'memory-peak.txt').read_text()) // 1024
        detail = (finite + 'Neon\'s independent review passed. Under Leiqi\'s item 6a, record it as a whole-chip counterexample. Native SVA strict certification and infinite extension were not obtained. '
                  + 'Historical whole-chip solver and local results. ' + row['detail'])
        row.update(measurement('refuted', 'Verilator 5.037 · directed original-chip simulation', '', sim_wall, peak,
                               'Exact rerun, simulation wall time and build and simulation cgroup peak', '', '', detail,
                               VECTOR_EXP_TOP_RESULTS, VECTOR_EXP_TOP_REPORT))
        row.update(work_status='Recorded under item 6a', next_action='Retain both finite mismatches and their strict certification status',
                   eta_utc='Settled', alternative_evidence=rel(VECTOR_EXP_TOP_AUDIT), waveform=rel(waveform))
        return
    row['detail'] += '. ' + finite
    row.update(work_status='Finite original-chip mismatch evidenced. Whole-chip outcome pending',
               next_action='Review finite mismatch evidence and whole-chip acceptance criteria', eta_utc='Awaiting whole-chip evidence review',
               alternative_evidence=rel(VECTOR_EXP_TOP_REPORT), waveform=rel(waveform))


def masked_reduction_replays():
    for mode in ('sum', 'max'):
        case = VECTOR_REDUCTION_MASKED / mode
        result = case / 'result.tsv'
        if not result.is_file():
            continue
        attempt, = rows(result)
        assert attempt['property'] == f'plena_isa_chip_vector_fp12.v_red_{mode}__chip_reduction_result'
        assert int(attempt['tree_input']) == int(attempt['packet']) + 2
        assert int(attempt['compare']) == int(attempt['packet']) + 31
        assert (attempt['rmask'], attempt['recorded_mask'], attempt['packed_tree_input']) == ('1', 'fe', '0' * 27)
        assert all(re.fullmatch('[0-9a-f]{3}', attempt[k]) for k in ('actual', 'reference'))
        matched = attempt['actual_valid'] == '1' and attempt['actual'] == attempt['reference']
        assert attempt['status'] == ('finite_match' if matched else 'finite_mismatch')
        yield mode, case, attempt


def masked_reduction_detail(attempt):
    return (f"Frozen original-chip reset anchor at #{attempt['anchor']}. At #{attempt['mask_write']}, write mask 0x{attempt['recorded_mask']} within Q. "
            f"At #{attempt['command']} command rmask={attempt['rmask']}, only A/S valid at #{attempt['packet']}. "
            f"Original A0=0x{attempt['raw_a'][-3:]} and S=0x{attempt['raw_s']}. All nine tree input slots are zero at #{attempt['tree_input']}. "
            f"At original p+31, #{attempt['compare']} samples valid={attempt['actual_valid']}, "
            f"actual 0x{attempt['actual']}, original reference 0x{attempt['reference']}. ")


def record_masked_reduction(by_property, choices):
    review = ({row['property']: row for row in rows(VECTOR_REDUCTION_MASKED_REVIEW)}
              if VECTOR_REDUCTION_MASKED_REVIEW.is_file() else {})
    for mode, case, attempt in masked_reduction_replays():
        row = by_property[attempt['property']]
        if row['verdict'] != 'pending' or attempt['status'] != 'finite_mismatch':
            continue
        finite = masked_reduction_detail(attempt)
        review_row = review.get(attempt['property'])
        waveform = case / 'replay.vcd'
        if choices.get('6') == 'a' and review_row and review_row['status'] == 'confirmed':
            independent = ROOT / review_row['evidence']
            assert independent.is_file()
            sim_wall = re.search(r'walltime ([\d.]+) s', (case / 'sim.log').read_text())[1]
            peak = int((case / 'memory-peak.txt').read_text()) // 1024
            prior = row['other_evidence']
            detail = (finite + 'Independent review passed. Under Leiqi\'s item 6a, record it as a whole-chip counterexample. Native SVA strict certification and infinite extension were not obtained. '
                      + 'Historical whole-chip solver record. ' + row['detail'])
            row.update(measurement('refuted', 'Verilator 5.037 · directed original-chip simulation', '', sim_wall, peak,
                                   'Simulation wall time and cgroup peak' + (' (including build)' if mode == 'sum' else ''), '', '',
                                   detail, case / 'result.tsv', prior))
            row.update(work_status='Recorded under item 6a', next_action='Retain the finite mismatch and strict certification status',
                       eta_utc='Settled', alternative_evidence=rel(independent), waveform=rel(waveform))
        else:
            row['detail'] += '. ' + finite
            row.update(work_status='Finite original-chip mismatch evidenced. Independent review pending', next_action='Review the original antecedent, mask, and waveform',
                       eta_utc='Awaiting independent review', alternative_evidence=rel(VECTOR_REDUCTION_MASKED_REPORT),
                       waveform=rel(waveform))


def record_pm_witness_start(by_property, now):
    timing = PM_LASSO_TRIAL / 'timing.tsv'
    row = by_property['plena_kinds_chip_l1_spec.pm_prefetch_valid_reset']
    if row['verdict'] == 'pending' and PM_LASSO_ARCHIVE.is_file():
        assert '**Result**: `TIMEOUT`' in PM_LASSO_ARCHIVE.read_text()
        row['detail'] += '. The original 9-frame whole-chip loop timed out at 480.492 seconds with a peak of 4,564.39 MiB and no VCD or certificate'
        row['next_action'] = 'Retain the original model\'s full state. A short single-transition loop trial is assigned'
        return
    if row['verdict'] != 'pending' or not timing.is_file():
        return
    events = {item['event']: item for item in rows(timing)}
    began = dt.datetime.fromisoformat(events['start']['utc'].replace('Z', '+00:00'))
    deadline = began + dt.timedelta(minutes=8)
    if 'end' in events or now >= deadline:
        return
    row['detail'] += '. The original whole-chip short trial reached strict loop certification with BMC bound 1 and up to 8 loop transitions'
    row['next_action'] = 'Check the native certificate\'s trigger sample, closure frames, and original-chip constraints'
    row['eta_utc'] = f'{deadline:%m-%d %H:%M:%S} UTC task deadline'


def link(label, path, line=''):
    target = str(ROOT / path)
    where = f':{line}' if line else ''
    return f'[{label}]({target}{where})'


def table_line(row, replay_sections):
    prop = row['property'].split('.', 1)[-1]
    top = row['property'].split('.')[0]
    status = LABELS[row['verdict']]
    if row['depth']:
        status += f" · d{row['depth']}"
    if row['verdict'] != 'proved':
        status += ' · ' + row['detail']
    if row['verdict'] == 'proved':
        mib = int(row['peak_kib']) / 1024
        status += f" · {row['engine']} · {row['wall_s']} seconds · {mib:.1f} MiB"
    action = row['next_action']
    evidence = link('Evidence', row['evidence'])
    if row['verdict'] == 'proved' and row['property'].startswith((CSR_RESET_NO, CSR_SET)):
        status += ' · ' + row['detail']
        evidence += ' · ' + link('Original d10 antecedent evidence', row['other_evidence'])
    elif row['verdict'] == 'proved' and row['property'] in RESET:
        status += ' · ' + row['detail']
        evidence += ' · ' + link('Early d10 evidence', row['other_evidence'])
    elif row['verdict'] == 'proved' and row['property'] in (
            FLOAT_READBACK, FLOAT_MAX_PRESERVE, FLOAT_MAX_RESULT, FLOAT_SQRT_RESULT,
            *FLOAT_CASE_B_PRESERVE, *FLOAT_FWD_LOGS):
        status += ' · ' + row['detail']
        evidence += ' · ' + link('Original run log', row['other_evidence'])
        fwd_log = FLOAT_FWD_LOGS.get(row['property'])
        if fwd_log:
            evidence += ' · ' + link('Original fwd run log', fwd_log)
    elif row['work_status'] == DECISION7_NOTE:
        status += ' · ' + row['detail']
        evidence += ' · ' + link('Original-chip check', row['other_evidence'])
    if row['alternative_evidence']:
        alt = row['alternative_evidence']
        label, section = replay_sections.get(alt, ('Follow-up check', ''))
        evidence += ' · ' + link(label, alt, section)
    if row['waveform']:
        evidence += ' · ' + link('Waveform', row['waveform'])
    return (f"| {top} | {link(prop, row['source'], row['source_line'])} | {status.replace('|', '&#124;')}"
            f" | {row['vacuous']} | {evidence} | {action} | {row['eta_utc']} |")


def chip_counts_line(report_rows):
    counts = Counter(row['verdict'] for row in report_rows)
    return f"| Whole chip | {len(report_rows)} | " + ' | '.join(str(counts[verdict]) for verdict in LABELS) + ' |'


def vacuous_counts(report_rows):
    counts = Counter(row['vacuous'] for row in report_rows)
    bounded_misses = 0
    for state, count in counts.items():
        validate_vacuity(state, 'ledger')
        if state not in (TRIGGERED, NEVER_TRIGGERED, UNCHECKED):
            bounded_misses += count
    return {TRIGGERED: counts[TRIGGERED], 'Not triggered within N cycles': bounded_misses,
            NEVER_TRIGGERED: counts[NEVER_TRIGGERED], UNCHECKED: counts[UNCHECKED]}


def markdown(report_rows, stamp, observations, memory_pdr, common_cover, cover_timeouts, checkpoint, choices):
    replay_sections = {
        rel(path): (label, next(i for i, text in enumerate(path.read_text().splitlines(), 1)
                                if text.startswith(f'## {section}. ')))
        for path, section, label in (
            (INT_MEMORY_LIFT_AUDIT, 5, 'Opus independent resampling, section 5'),
            (ADD_FORWARD_AUDIT, 5, 'Opus independent resampling, section 5'),
            (PASS_ADDR2_AUDIT, 4, 'Opus independent resampling, section 4'),
            (COMP_ADDR2_AUDIT, 4, 'Opus independent resampling, section 4'),
            (RECI_LEAF_AUDIT, 6, 'Neon leaf-level evidence, section 6'),
        ) if path.is_file()
    }

    lines = [
        f'# Original PLENA spec · per-property verification of {len(report_rows)} whole-chip properties',
        '',
        f'Updated {stamp}. The goal is an unbounded proof or counterexample for each of the 87 properties. A bounded pass is an intermediate state. '
        + ('Directed original-chip simulation counterexamples are recorded under item 6a. The table below lists per-property evidence. ' if choices.get('6') == 'a'
           else 'GP0 is recorded as a counterexample based on the original-chip waveform under Leiqi\'s acceptance criteria. ')
        + 'See the long-term TSV for historical bounds, configurations, and complete evidence. ',
        '',
        '| Scope | Total | Unbounded proof | Bounded pass | Counterexample | Pending |',
        '| --- | ---: | ---: | ---: | ---: | ---: |',
    ]
    lines.append(chip_counts_line(report_rows))
    lines.extend(('', 'Vacuity distribution is ' + ', '.join(
        f'{state} {count} ' + ('property' if count == 1 else 'properties')
        for state, count in vacuous_counts(report_rows).items()
    ) + '.'))
    approved = choices.get('7') == 'approved' and choices.get('8') == 'approved'
    if approved:
        lines[-1] += ' pinstr_d_ready_tie is the unchecked property. The original assertion has no explicit antecedent.'
    legacy = sum('Crisp c82f61c depth 20 passed' in row['historical'] for row in report_rows)
    vector_plan = ''
    if (VECTOR_BITWUZLA / 'assertion/start.tsv').is_file():
        if (VECTOR_BITWUZLA / 'outcomes.tsv').is_file():
            vector_plan = '. See the per-phase Bitwuzla follow-up results for the unchanged model. ' + link('Bitwuzla results', rel(VECTOR_BITWUZLA / 'outcomes.tsv'))
        else:
            vector_plan = '. The unchanged fd5ef342/Bitwuzla depth 27 run has started. ' + link('Bitwuzla rerun command', rel(VECTOR_BITWUZLA / 'assertion/command.sh'))
    vector_fix = REF.parent / 'ebmc/13-yices-packed-past.md'
    if vector_fix.is_file():
        vector_plan += ('. EBMC Spec 13 fixed the shared quantifier root cause. Retain the historical unchanged d27/d35/d35 reruns. '
                        if choices.get('6') == 'a' else '. EBMC will fix the shared quantifier issue first. Schedule resources together for unchanged d27/d35/d35 reruns. ')
        vector_plan += link('EBMC Spec 13', rel(vector_fix))
    pdr_queue = PRIORITY_PDR / 'wrapper-queue.tsv'
    pdr_queue_note = (
        'The 34 properties whose original first diagnostic was an IC3 transition constraint are queued by original property in four wrappers, ext 3, kinds 6, scalar 1, and CSR 24. '
        + link('Whole-design PDR queue', rel(pdr_queue))
        if pdr_queue.is_file() else ''
    )
    ext_pause = PRIORITY_PDR / 'runs/001-ext_20260801_spec/attempt-status.tsv'
    if ext_pause.is_file():
        pdr_queue_note += (
            ' The first Ext run took 312.26 seconds with a cgroup peak of 18,649,710,592 bytes. It released memory for Vector EXP and other tasks. '
            ' The incremental TSV was retained. There was no OOM or final outcome when stopped. '
            + link('First Ext stop record', rel(ext_pause))
        )
    spec43_trial_note = (
        'The local Spec 43 candidate from the same source let unchanged int_memory reach new IC3 solving. Under the 600-second limit it ran 601.10 seconds and peaked at 18,230,724 KiB RSS. '
        'It exited 124 with no OOM or property verdict. Release 83e914af from the same source tree entered main 094d7e4d through Crisp #55. '
        + link('Unchanged PDR timeout evidence', rel(SPEC43_TRIAL))
        + ' · ' + link('Spec 43 release gate', 'docs/ref/ebmc-spec43-disabled-sequence.md')
        if SPEC43_TRIAL.is_file() else ''
    )
    bmc_updates = []
    r4 = next(row for row in report_rows if row['property'] == R4_PROP)
    if r4['verdict'] == 'refuted' and r4['alternative_evidence'] == rel(R4_AUDIT):
        bmc_updates.append(
            'ext_r4_mask_op_not_issued is recorded as a finite counterexample in the original model with no explicit reset. Crisp c82f61c\'s arbitrary-initial-state trace satisfies the sole assumption. '
            'At step1 issued_c_valid=1 and issued_c_op=0x2e. Strict replay ran out of memory with no final. '
            + link('Opus waveform review', r4['alternative_evidence']) + ' · ' + link('Historical whole-chip VCD', r4['waveform'])
            + ' · ' + link('Strict replay progress', r4['other_evidence']) + ' · ' + link('Spec 44 acceptance basis', rel(SPEC44))
        )
    sub_vv = next(row for row in report_rows if row['property'] == VECTOR_SUB_VV)
    if sub_vv['verdict'] == 'refuted' and sub_vv['alternative_evidence'] == rel(VECTOR_SUB_AUDIT):
        bmc_updates.append(
            'Vector SUB_VV gives actual 0x3e0 against original reference 0xbe0 at #84, with wreq=1 at #82, two cycles before comparison. Neon checked the complete antecedent and mismatch. '
            'Recorded as a finite original-chip counterexample under item 6a. Native strict certification and infinite extension were not obtained. '
            + link('Independent review', rel(VECTOR_SUB_AUDIT)) + ' · ' + link('Original-chip VCD', sub_vv['waveform'])
        )
    add_int = next(row for row in report_rows if row['property'] == ADD_INT_CHIP)
    if add_int['verdict'] == 'refuted' and add_int['alternative_evidence'] == rel(ADD_INT_CHIP_AUDIT):
        bmc_updates.append(
            'Scalar ADD_INT matches the complete original-chip antecedent at #52–#55. At #57 the actual value is 0x00000007 and the original reference is 0x0000012a. '
            'Recorded as a finite counterexample under item 6a. Native strict certification was not obtained. '
            + link('Original property, cycle-by-cycle check, and configuration', rel(ADD_INT_CHIP_AUDIT)) + ' · ' + link('Original-chip VCD', add_int['waveform'])
        )
    if choices.get('6') == 'a' and SCALAR_GP0_SIX_AUDIT.is_file():
        bmc_updates.append(
            'Original-chip replays of ADDI_INT, SUB_INT, and MUL_INT match their complete original antecedents, with gp0 forwarding mismatches at #57, #57, and #58 respectively. '
            'Recorded as finite counterexamples under item 6a. Native strict certification was not obtained. '
            'LUI_INT and LOOP_START PASS operations read nonzero rd. The first LOOP_END PASS also reads a nonzero address under the original property bindings and decoder rs1=rd. '
            + ('All three are recorded as unbounded proofs under item 7. ' if approved else 'All three remain pending. ')
            + link('Checks of the six properties, original-chip inputs, and VCDs', rel(SCALAR_GP0_SIX_AUDIT))
        )
    bmc_updates.extend((
        'Local control and data for LUI_INT and LOOP_START were proved by k-induction and passed final lifting and independent review. The consequents hold on finite original-chip witnesses to the complete antecedents. '
        'Local safety for the LOOP_END numerical property was proved and independently reviewed. V2 with paired LOOP_START matches through the skid path at #65–#68. The consequent holds at #70. '
        + ('All three are recorded as unbounded proofs under item 7. ' if approved else 'All three still await decisions item 7. ')
        + link('Final lifting review', rel(SCALAR_LIFT_FINAL)) + ' · '
        + link('Independent review', rel(SCALAR_LIFT_INDEPENDENT)) + ' · '
        + link('LUI and LOOP_START original-chip witnesses', rel(SCALAR_CHIP_WITNESS)) + ' · '
        + link('LOOP_END V2 original-chip witness', rel(SCALAR_LOOP_END_WITNESS)),
        'Local COMP_ADDR control and data were proved at k=16 and passed independent review. The original chip matches fully at #37–#43, and the consequent holds at #44. '
        'G2 LOOP_END preservation safety was lifted and independently reviewed. The original chip matches fully at #37–#47, and the consequent holds at #48 (gp1=0, no paired LOOP_START). '
        + ('Both are recorded as unbounded proofs under item 7. ' if approved else 'Both still await decisions item 7. ')
        + link('COMP_ADDR review and original-chip witness', rel(COMP_ADDR_WITNESS)) + ' · '
        + link('G2 LOOP_END original-chip witness', rel(G2_LOOP_END_WITNESS)),
        ('The 18 FP properties were initially recorded as original-model bounded passes under item 8. ' if approved else 'The 18 FP properties still await decisions item 8. ')
        + 'The gated projection remains reachable at d24. The old-bundle drain lemma does not hold. '
        + link('Gating run records', rel(FP_GATED_PREFIX / 'README.md')) + ' · '
        + link('Old-bundle drain lemma review', rel(FP_STALE_DRAIN_AUDIT)),
    ))
    if VECTOR_SUB_VF_AUDIT.is_file():
        bmc_updates.append(
            'Vector SUB_VF _2 and _9 each have one complete finite original-chip trigger. The instruction issues at #69, is sampled at #71, and has write request 1 at #82. '
            'Both match the recomputed original VF reference at #84. lane0 is 0x000, and the other lanes are 0xbe0 and 0x3e0 respectively. '
            + ('Both are recorded as unbounded proofs under item 7. ' if approved else 'Both remain pending. ')
            + link('Original antecedent and VF reference review', rel(VECTOR_SUB_VF_AUDIT)) + ' · '
            + link('_2 original-chip VCD', rel(VECTOR_SUB_VF_RUNS / 'vsubvf-sub2/replay.vcd')) + ' · '
            + link('_9 original-chip VCD', rel(VECTOR_SUB_VF_RUNS / 'vsubvf-rsub9/replay.vcd'))
        )
    add_mul_reports = [(directory.upper().replace('-', '_') + '_' + opcode, VECTOR_ADD_MUL_RUNS / directory / 'REPORT.md')
                       for directory, opcode, _, _ in VECTOR_ADD_MUL_CASES]
    if all(report.is_file() for _, report in add_mul_reports):
        bmc_updates.append(
            'Vector ADD_VV_1, ADD_VF_1, MUL_VV_3, and MUL_VF_3 each have one complete finite positive original-chip example. '
            'Both ADDs match the original reference at #84 and both MULs at #82. '
            + ('All four are recorded as unbounded proofs under item 7. ' if approved else 'All four remain pending. ')
            + link('Four original-chip replay summaries', rel(VECTOR_ADD_MUL_REPORT)) + ' · '
            + ' · '.join(link(name + ' cycle-by-cycle evidence and VCD', rel(report)) for name, report in add_mul_reports)
        )
    if VECTOR_SWEEP_AUDIT.is_file():
        bmc_updates.append(
            'Opus swept 32 operand sets for each of ADD_VV_1, ADD_VF_1, MUL_VV_3, MUL_VF_3, SUB_VF_2, and SUB_VF_9. '
            'Each has 32/32 complete matches, 32/32 satisfied consequents, and 0 mismatches. '
            + ('All six are recorded as unbounded proofs under item 7. ' if approved else 'All six remain pending. ')
            + link('Sweep review and six original TSVs', rel(VECTOR_SWEEP_AUDIT))
        )
    for _, report, detail in fp_prefix_proof_evidence():
        if approved:
            detail = detail.removesuffix(', whole-chip outcome pending')
        bmc_updates.append(detail + '. ' + link('Original final, command, and resources', rel(report)))
    reci = next(row for row in report_rows if row['property'] == VECTOR_RECI)
    if reci['verdict'] == 'refuted' and reci['alternative_evidence'] == rel(RECI_UNDRIVEN_AUDIT):
        bmc_updates.append(
            'The legal Vector RECI program matches the complete original window at #152–#166. At #166 lane0 gives 0x01F against the original reference 0x7DF. '
            'The original SALT default --undriven seq allows undriven fp_reciprocal.leading_zeros[5:4] to vary freely each cycle. '
            'Local d24 BMC also returned REFUTED. Default two-state Verilator sets both bits to 0, and the control using the same program passes. '
            'Recorded as a finite counterexample under item 6a. Strict infinite extension was not certified. '
            + link('Opus original-chip and local evidence', rel(RECI_UNDRIVEN_AUDIT)) + ' · ' + link('Original-chip VCD', reci['waveform'])
        )
    if RECI_LEAF_AUDIT.is_file():
        bmc_updates.append(
            'The earlier RECI leaf-level finite prefix at d6 gave 0x63f at cycle 6 against original reference 0x7df, in 0.30 seconds at 42.9 MiB. '
            + link('Independent review and leaf-level VCD', rel(RECI_LEAF_AUDIT), replay_sections[rel(RECI_LEAF_AUDIT)][1])
        )
    if RECI_CHIP_D72_AUDIT.is_file():
        bmc_updates.append(
            'Original-chip Vector RECI d72 ran 179.76 seconds in Properties elaboration, hit the 24 GiB hard cap, and was OOM-killed. '
            'It did not reach Yices. No VCD or property verdict. '
            + link('Neon\'s command, original log, and resources', rel(RECI_CHIP_D72_AUDIT))
        )
    if (RECI_FIXED_D72 / 'RUN.md').is_file():
        bmc_updates.append(
            'The fixed #72 Vector RECI monitor had one actual d72 run. Property elaboration took 54.663 milliseconds and reached Yices. '
            'The whole service hit the 24 GiB hard cap at 285.184 seconds and ran out of memory. No SAT/UNSAT verdict or VCD. '
            + link('Fixed #72 command and per-phase evidence', rel(RECI_FIXED_D72 / 'RUN.md'))
        )
    setup_vacuity = {
        prop for prop, _, update in observations
        if prop.split('.', 1)[0] in INT_STARTUP_GROUPS and update['depth'] == '20' and update['verdict'] == 'vacuous'
    }
    if setup_vacuity:
        cover_note = (
            'The first PASS_ADDR is a shared requirement for the six properties at the short bound. '
            + link('Original antecedent query queue', rel(INT_COVER_QUEUE))
            if INT_COVER_QUEUE.is_file() else
            'Checking the first actual issue and the minimum window for the complete antecedent. '
        )
        bmc_updates.append(
            f"All {len(setup_vacuity)} tested int_memory, int_preserve_g1, and int_effects properties are vacuous at depth 20 after cold start. "
            + cover_note
        )
        if INT_WINDOWS_REPORT.is_file():
            bmc_updates.append(
                'Checking each source property shows the first PASS_ADDR must be at #4–13, with loop no later than #14. '
                ' The 32-word fetch, direct Top wiring, and decoder reset give a conservative lower bound of #33 for PASS_ADDR. '
                + (' Query the six complete original antecedents individually at d48, starting with loop. ' if common_cover else
                   ' Common d44 and six complete d48 covers are queued, awaiting resources from CSR and official whole-design PDR. ')
                + link('Window derivation and per-property source evidence', rel(INT_WINDOWS_REPORT))
            )
        if common_cover:
            bmc_updates.append(
                f"The original whole-chip common prefix `idle×3 → PASS_ADDR` at depth {common_cover['depth']} "
                f"was queried with EBMC {common_cover['ebmc'][:8]}/Yices and timed out at {common_cover['wall_seconds']} seconds, "
                f"with a process-tree peak of {common_cover['peak_tree_MiB']} MiB and no SAT or UNSAT verdict. "
                + link('Common d44 measurement TSV', rel(INT_COMMON_COVER))
            )
        for result, evidence in cover_timeouts.values():
            bmc_updates.append(
                f"The complete antecedent `{result['cover']}` was queried at depth {result['depth']} with EBMC {result['ebmc'][:8]}/Yices, "
                f"timing out at {result['wall_seconds']} seconds with a process-tree peak of {result['peak_tree_MiB']} MiB and no SAT or UNSAT verdict. "
                + link('Complete antecedent measurement TSV', rel(evidence))
            )
        if INT_COVER_PAUSE.is_file():
            bmc_updates.append(
                'The deeper queue was paused after common d44 and four complete d48 queries timed out. STORE stopped just after launch with no verdict. store/load did not start. '
                + link('Queue pause record', rel(INT_COVER_PAUSE))
            )
        if INT_G2_REPORT.is_file():
            bmc_updates.append(
                'Ten other G2 and interface properties also require that first PASS_ADDR. The latest G2 cycle is 13 and the four short interface properties require cycle 17 at the latest. '
                'Dependent ADD requires cycle 14 at the latest. All precede the cycle 33 lower bound. '
                + link('Ten antecedents and official TSV', rel(INT_G2_REPORT))
            )
    pdr_command = INT_MEMORY_OFFICIAL / 'command.txt'
    official_note = (
        'Official unchanged Crisp whole-design PDR for int_memory was launched separately. The original Spec 27 SALT keeps the same SHA-256, the cgroup cap is 20 GiB, and the original task wall-time limit is 1,800 seconds. '
        + link('Official replay command', rel(pdr_command))
        if pdr_command.is_file() else ''
    )
    if memory_pdr:
        official_note = (
            f"The official Crisp PDR with a byte-identical Spec 27 SALT finished in {memory_pdr['wall']} seconds, "
            f"with a peak of {int(memory_pdr['peak']):,} KiB, exit {memory_pdr['exit']}, "
            f"and status {memory_pdr['verdict']}. {memory_pdr['detail']}. "
            + link('Official PDR CLI', rel(memory_pdr['cli']))
            + ' · ' + link('Incremental TSV', rel(memory_pdr['journal']))
        )
    if KINDS_INTERRUPTED.is_file():
        bmc_updates.append(
            'Both first-round kinds runs were stopped manually during the whole-chip antecedent query, with no final. '
            + link('Interruption, archive, and end-of-queue status', rel(KINDS_INTERRUPTED))
        )
        kinds_audit = KINDS_TAIL / 'SUMMARY.txt'
        if not TAIL_CONSOLIDATION.is_file() and kinds_audit.is_file() and any(
            by_row['verdict'] == 'pending' for by_row in report_rows if by_row['property'] in KINDS_RESET_CASES
        ):
            same_depth = KINDS_TAIL / 'cov_d20.time'
            bmc_updates.append(
                'Neither original kinds assertion has a counterexample at depth 20. Their shared rst condition has a replayable witness at depth 1. '
                + ('The fixed-point d20 Yices query timed out at 300.45 seconds with a peak of 4,128,200 KiB. Word-level Z3 on the same model is queued. '
                   if same_depth.is_file() else 'Same-bound reachability awaits an original-model witness extending to cycle 20. ')
                + link('Two independent evidence sets and commands', rel(kinds_audit))
            )
        if any(row['wrapper'] == SCALAR_STARTUP for row in rows(KINDS_INTERRUPTED)):
            scalar_split = KINDS_INTERRUPTED.parent / 'split_manifest.tsv'
            split_link = ' · ' + link('Properties by slot', rel(scalar_split)) if scalar_split.is_file() else ''
            bmc_updates.append(
                'The first Scalar run stalled on the individual gp0 antecedent query and was stopped with no final. The same original wrapper was split into seven official d20 runs and a single gp0 run. '
                + link('Scalar interruption evidence', rel(KINDS_INTERRUPTED))
                + split_link
            )
        if any(row['wrapper'] == FLOAT_BATCH for row in rows(KINDS_INTERRUPTED)):
            bmc_updates.append(
                'The first round of ten FP properties stopped during main assertion batch B221, before antecedent checks. The incremental TSV has no final. '
                ' Run the seven scalar properties first, then the eight long FP antecedents. Run fp0 separately and move the individual s_map_v_fp run later in the queue. '
                + link('FP interruption evidence', rel(KINDS_INTERRUPTED))
            )
    refresh_table = KINDS_INTERRUPTED.parent / 'per_property_results.tsv'
    refresh_rows = list(rows(refresh_table))
    if refresh_rows:
        detail_by_wrapper = Counter(row['wrapper'] for row in refresh_rows)
        packages = sum(detail_by_wrapper[name] == size for name, size in NEON_WRAPPER_TOTALS.items())
        vacuities = sum(row['status'] == 'vacuous' for row in refresh_rows)
        split_manifest = refresh_table.parent / 'split_manifest.tsv'
        slot_note = ''
        if split_manifest.is_file():
            slots = len({row['task_key'] for row in refresh_rows})
            slot_note = f"Completed {slots}/{sum(1 for _ in rows(split_manifest))} slots. "
        bmc_updates.append(
            f'The official non-CSR refresh finished {packages}/10 original wrappers and recorded {len(refresh_rows)}/46 properties, including {vacuities} that were vacuous at depth 20. '
            + slot_note
            + link('Non-CSR per-property results', rel(refresh_table))
        )
    if SCALAR_WINDOWS.is_file():
        bmc_updates.append(
            'The seven split Scalar properties have official d20 vacuous results. All require PASS_ADDR readback at cycle 2 or later, and the original wiring excludes it during cycles 2–32. '
            + link('Seven source-property counts and finals', rel(SCALAR_WINDOWS))
        )
    if FP_WINDOWS_REPORT.is_file():
        bmc_updates.append(
            'FP and FP preservation have 17 properties in total. The two EXP properties have earliest antecedent/consequent cycles of 30/31 and 28/29 respectively. Their sequence length explains d20 vacuity. '
            ' The other 15 fit within d20 syntactically. The cycle 37 lower bound applies only to LD_OUT from newly fetched instructions. Old execution-stage values and stall recovery need separate evidence. '
            + link('Original FP property windows and execution-stage path', rel(FP_WINDOWS_REPORT))
        )
    gp0_audit = TAIL_EVIDENCE / 'scalar_gp0/SUMMARY.txt'
    fp0_audit = TAIL_EVIDENCE / 'fp_fp0/SUMMARY.txt'
    if TAIL_CONSOLIDATION.is_file():
        pm_note = 'Prioritize a short local PDR run with the new version at one pending original kinds proof point. '
        if PM_CONE_REPORT.is_file():
            pm_note = 'The new local pm PDR actually targeted the whole u_dut and reached 8 GiB. '
            if (PM_CONE_ARCHIVE / 'VERSIONS.txt').is_file():
                pm_note += 'Hand-projected cone PDR can lift to whole-chip unbounded safety after independent wiring review. '
                if (RST_LASSO / 'SUMMARY.txt').is_file():
                    pm_note += ('The original model triggers rst at #0. EBMC natively certified the strict full-state back edge #0→#1 in 25.052 seconds with a peak of 1,154.57 MiB. '
                                'The three properties for pm matrix prefetch, vector element valid, and matrix scale ready are recorded as whole-chip unbounded proofs. '
                                + link('Original-chip closure and VCD verification', rel(RST_LASSO / 'SUMMARY.txt')))
                else:
                    pm_note += 'Infinite extension of the trigger remains to be proved. '
            else:
                pm_note += 'A smaller reset path has been verified. The whole-chip outcome awaits independent review. '
            pm_note += link('pm short trial and reset path', rel(PM_CONE_REPORT))
        bmc_updates.append(
            'The five original assertions across four end-of-queue groups had no counterexample in independent d20 runs. Original-model short-bound witnesses were obtained for kinds, gp0, and fp0. '
            'Evidence collection at the same bound paused due to timeouts or memory caps. '
            + link('Original assertions, waveforms, and same-bound query records', rel(TAIL_CONSOLIDATION))
            + ' ' + pm_note
        )
    elif gp0_audit.is_file() and fp0_audit.is_file():
        bmc_updates.append(
            'The independent original gp0 and fp0 assertions have no counterexamples at d20. Original-model d5 waveforms confirm the gp0 antecedent at cycle 1 and fp0 at cycles 3–4. '
            'A d20 witness with the same original wrapper and cold-start reset is queued. '
            + link('Independent gp0 evidence', rel(gp0_audit)) + ' · ' + link('Independent fp0 evidence', rel(fp0_audit))
        )
    for prop, _, update in observations:
        evidence = link('Official BMC evidence', update['evidence'])
        if prop == INT_MEMORY and update['depth'] == '20' and update['verdict'] == 'vacuous':
            bmc_updates.append(f"Official BMC for int_memory at depth 20 was bounded vacuous, in {update['wall_s']} seconds at {int(update['peak_kib']):,} KiB. " + evidence)
        elif prop == 'ext_20260801_spec.ext_r8_accept_atomic' and 'vacuity check timed out' in update['detail']:
            bmc_updates.append('The Ext accept atomic original assertion passed at depth 20. The antecedent query did not finish within the 1,800-second task limit, and the final was unknown. ' + evidence)
        elif prop == FLOAT_ZERO and 'vacuity check timed out' in update['detail']:
            bmc_updates.append(
                f"The official fp0-only d20 result was unknown. The original assertion had no counterexample, and the antecedent query timed out. It ran {update['wall_s']} seconds, "
                f"peaking at {int(update['peak_kib']) / (1024 ** 2):.2f} GiB. "
                + evidence
            )
    use_local = choices.get('5') == 'b'
    decision_note = (
        'Items 7 and 8 were approved on 11/23. Item 7 records 26 unbounded proofs, including fp0 and EXT R8. '
        'When item 8 was approved, 18 FP properties were recorded as bounded passes at their measured depths. Sixteen were d40, MAX preservation was d52, and MAP_V first element was d16. See the per-property table for current depths. '
        'The three two-cycle reset properties were promoted to unbounded proofs by whole-design word-level k-induction k=4. '
        + link('Item 7 input', rel(DECISION7_BATCH)) + ' · ' + link('Item 8 input', rel(DECISION8_BATCH))
        + ' · ' + link('Decision record', rel(PROJECT_DECISIONS))
        if approved else
        'Item 5 selected b, shifting the whole-chip effort to liftable local veval unbounded proofs. '
        + link('Decision record', rel(PROJECT_DECISIONS)) + ' · ' + link('First-batch queue', rel(LOCAL_PDR_QUEUE))
    )
    main_path = ('First check Spec 27 local proof points, clocks and resets, interface constraints, and transfer premises. Verify for each property whether the result lifts to the original assertion. '
                 if use_local else 'First complete missing official whole-chip bounded results and the five late triggers, then continue the Spec 27 submodule unbounded controls. ')
    if LOCAL_PDR_ATTEMPTS.is_file():
        bmc_updates.append(
            'Both EXP properties lowered fully to scalar_machine_init with their original reset and interface bindings and zero new assumptions. '
            'Preservation took 15.631 seconds at 335.72 MiB and numerical correctness took 15.849 seconds at 370.42 MiB. Both returned unknown during Büchi conversion of [*0:$]. '
            'Independent wiring and reference-function review passed. Lifting safety awaits local proof. '
            + link('Spec 27 local trial ledger', rel(LOCAL_PDR_ATTEMPTS))
            + ' · ' + link('Actual bindings and short reproduction', 'docs/ref/spec27-fp-late-pdr.md')
        )
        if EXP_REPEAT_REPORT.is_file():
            bmc_updates.append(
                'The EBMC Spec 12 release 01f53566 acceptance build generated Spot input for both frozen EXP properties. Both reached the limit at 119.01 seconds without entering IC3. '
                'Crisp #57 merged the new gitlink. EBMC is diagnosing Spot conversion, and Crisp is continuing to split the safety obligations. '
                + link('Release, acceptance checks, and evidence from both Spot runs', rel(EXP_REPEAT_REPORT))
                + ' · ' + link('EBMC Spec 14', 'docs/ebmc/14-fp-exp-spot.md')
            )
        if all((EXP_SPOT_WINDOW / case / 'stage.txt').is_file() for case in ('preserve', 'result')):
            bmc_updates.append(
                'The Spec 14 prototype bypassed the original Spot bottleneck and entered new IC3 for both frozen local cases. Both reached the original 119-second limit with no property verdict. '
                'The serial window closed at 16:06:24.766 UTC and was handed off to Spec 13 Vector EXP. '
                + link('Per-item window timestamps', rel(EXP_SPOT_WINDOW / 'times.tsv'))
                + ' · ' + link('Preservation phases', rel(EXP_SPOT_WINDOW / 'preserve/stage.txt'))
                + ' · ' + link('Numerical phases', rel(EXP_SPOT_WINDOW / 'result/stage.txt'))
            )
        if EXP_SPOT_RELEASE.is_file() and '2d274b5a8e73f36e9ea99b533ff9fd7f840c2fc9' in EXP_SPOT_RELEASE.read_text():
            bmc_updates.append(
                'EBMC Spec 14 shipped as 2d274b5a. Both frozen EXP runs entered IC3, but neither had a verdict within the original 119-second limit. A separate Crisp gitlink update is queued. '
                + link('Release and independent trial', rel(EXP_SPOT_RELEASE))
            )
        fp0_report = REF / 'spec27-fp0-local-pdr.md'
        if fp0_report.is_file():
            fp0_note = 'The next round narrows the model to original register-file read port 2 and the zero-address bypass. '
            if FP0_CUT_PROGRESS.is_file() and FP0_CUT_REPORT.is_file():
                fp0_note = ('The small projection of the original read port and zero-address bypass proved safe in 0.064 seconds at 21.69 MiB. '
                            'Independent wiring review confirms the safety proof lifts to the original chip. Infinite extension of the antecedent remains to be proved. '
                            + link('Small projection and replay material', rel(FP0_CUT_REPORT)))
            bmc_updates.append(
                'The full local fp0 PDR timed out at scalar_machine_init after 119.094 seconds, with a cgroup peak of 946.79 MiB. '
                'CLI unknown. The progress TSV contains only local records. '
                + link('Original trial, static cut points, and cycle-by-cycle data', rel(fp0_report))
                + ' ' + fp0_note
            )
    integer_cut = REF / 'spec27-int-second-local-pdr.md'
    if integer_cut.is_file():
        bmc_updates.append(
            'The local LOOP_END and LOAD checks both reached new IC3 initial-state SAT solving. Both were CLI unknown after the 1199-second limit. '
            'ADDI, SUB, and both LOOP preservation checks share ordinary writeback isolation. MUL retains its separate valid bit and priority. '
            + link('Integer trial phases, original-chip mapping, and six candidates', rel(integer_cut))
        )
    loop_zero = next(row for row in report_rows if row['property'] == LOOP_ZERO_REFUTED)
    if loop_zero['verdict'] == 'refuted':
        bmc_updates.append(
            'The original-chip LOOP_END zero-value case matches the complete antecedent at #49–#58. gp_out_1 at #59 is 0xffffffff, and the original consequent requires 0. '
            'Recorded as a finite counterexample under item 6a. Strict infinite extension was not certified. '
            + link('Original-chip cycle-by-cycle check and frozen configuration', rel(LOOP_ZERO_REFUTED_AUDIT)) + ' · '
            + link('Original-chip VCD', loop_zero['waveform'])
        )
    elif LOOP_ZERO_REPORT.is_file():
        loop_step = 'The next step adjusts only original fetch alignment. '
        if LOOP_ZERO_ALIGNED.is_file():
            loop_step = 'Both back-jump controls aligned c8. The FP stall still prevents the first PASS at c3, so the complete antecedent still does not match. '
        bmc_updates.append(
            'The original-chip LOOP_ZERO candidate confirms that decrementing zero reads back all 1s. The second PASS is one cycle late, with no complete trigger in 240 cycles. '
            + loop_step
            + link('Original-chip program, cycle-by-cycle gap, and inputs', rel(LOOP_ZERO_REPORT))
        )
    if STORE_CUT_REPORT.is_file():
        note = 'Next, split the obligation into write control and readback consistency. '
        if STORE_OBLIGATIONS_REPORT.is_file():
            note = ('Drain and forwarding PDR passed in 9.730 seconds. Word-level induction proved readback isolation safety. Antecedent certification timed out at 44.011 seconds. '
                    'Both obligations refer to the same original event. Independent review and original-chip triggering are pending. '
                    + link('Split obligations and results', rel(STORE_OBLIGATIONS_REPORT)))
        if (STORE_PROGRAM / 'match.tsv').is_file():
            note = ('Both safety obligations lift after independent review. The directed original whole-chip run matches the complete STORE antecedent at #144–154, and the consequent holds at #155. '
                    'All top-level inputs and the finite tail were delivered. The full original-model back edge remains to be proved. '
                    + link('Obligation review and original-chip waveform', rel(STORE_OBLIGATIONS_REPORT)))
        if STORE_CLOSURE.is_file():
            note += ('Full-hierarchy simulation found a candidate self-loop #175→#176. ' + link('Candidate tail back edge', rel(STORE_CLOSURE)))
        if STORE_SCALE.is_file():
            note += ('Yices measured peaks of 1.81/4.99 GiB at 6/21 frames. The measured slope projects over 32 GiB at the original long bound. Shorten the program first. '
                     + link('Measured resources and extrapolation', rel(STORE_SCALE)))
        bmc_updates.append(
            'The STORE preservation cut-point mapping was checked cycle by cycle. PDR reached its limit at 29.004 seconds with a sampled peak of 89.38 MiB. '
            'The CLI returned unknown, the TSV has only its header, and the archive lacks Crisp\'s exit code. '
            + link('Original cut point, log, and collection notes', rel(STORE_CUT_REPORT))
            + ' ' + note
        )
    if SPEC27_LIFT_REPORT.is_file():
        lift_note = ('All five existing local PDR safety proofs lift. pinstr has no antecedent. Vector element valid and matrix scale ready share an original-chip rst loop. '
                     'pwrite and the Ext request still need infinite antecedent evidence for their respective original models. ') if (RST_LASSO / 'SUMMARY.txt').is_file() else (
            'All five existing local PDR safety proofs lift. pinstr has no antecedent and retains its whole-chip unbounded result. The other four await original-chip infinite triggering. ')
        if (PWRITE_LASSO / 'SUMMARY.txt').is_file():
            lift_note = ('All five existing local PDR safety proofs lift. pinstr has no antecedent, and both rst properties share an original-chip loop. '
                         'The original-chip pwrite hbm_ready_to_write antecedent matches at #0 and closes a full-state loop #0→#1 in 68.851 seconds at 1,382.04 MiB. Record the whole-chip unbounded proof. '
                         + link('Strict original-chip pwrite certificate', rel(PWRITE_LASSO / 'SUMMARY.txt')))
            if (EXT_R8_LASSO / 'SUMMARY.txt').is_file():
                lift_note += (' The Ext request retains its sole original assumption. A valid with reset inactive matches at #0, and the full state closes at #0→#1 in 46.143 seconds at 1,357.41 MiB. Record the whole-chip unbounded proof. '
                              + link('Strict original-chip Ext request certificate', rel(EXT_R8_LASSO / 'SUMMARY.txt')))
            else:
                lift_note += ' The Ext request still needs infinite antecedent evidence on its original model. '
        bmc_updates.append(
            lift_note
            + link('Wiring and witness review for five properties', rel(SPEC27_LIFT_REPORT))
        )
    if EXT_ATOMIC_REPORT.is_file():
        bmc_updates.append(
            'The Ext accept atomicity same-cycle check has an unbounded PDR proof on free ports. Unlike the Ext request, its original antecedent requires A ready. Certify infinite original-chip extension separately. '
            + link('Unbounded safety proof and antecedent scope', rel(EXT_ATOMIC_REPORT))
        )
        if EXT_ATOMIC_TIMEOUT.is_file():
            bmc_updates.append(
                'Ext accept atomicity has finite SAT at #0 under the sole original assumption. Yices reached the limit checking two candidate back edges for two-transition, three-frame certification, in 90.265 seconds at 1,830.95 MiB, with no VCD. '
                + link('Original-chip per-phase timings and timeout record', rel(EXT_ATOMIC_TIMEOUT))
            )
        if EXT_ATOMIC_LOOP1_TIMEOUT.is_file():
            bmc_updates.append(
                'The original SMT2 copy fixing only back edge #1→#2 reached its limit at 90.244 seconds and 657.93 MiB. Run one same-bound BMC d2 on the original wrapper as the bounded fallback. '
                + link('One-line diff, hash, and timeout', rel(EXT_ATOMIC_LOOP1_TIMEOUT))
            )
        if (EXT_ATOMIC_BMC / 'SUMMARY.txt').is_file():
            bmc_updates.append(
                'Ext accept atomicity officially passed at depth 2 in #57 word-level BMC on the original wrapper, in 81.325 seconds with a cgroup peak of 1,421.08 MiB. '
                'Retain the d20 result with no counterexample and the unbounded extension timeouts. '
                + link('Official d2 CLI and progress', rel(EXT_ATOMIC_BMC / 'SUMMARY.txt'))
            )
    if FP_EXP_ISOLATION_REPORT.is_file():
        bmc_updates.append(
            'The smallest FP EXP preservation control cut is mapped to the original event monitor. Writeback isolation word-level induction did not converge at d32 in 0.335 seconds. Original RF readback under the same isolation guard proved in 0.589 seconds. '
            'Continue collecting evidence for writeback control and the original-chip antecedent. ' + link('Two obligations and cycle-by-cycle mapping', rel(FP_EXP_ISOLATION_REPORT))
        )
    if FP_EXP_INDUCTION_REPORT.is_file():
        bmc_updates.append(
            'The preservation-control induction superset allows an old SFU writeback at c0. Replay with real reset writes fpd only at c21. Eight control-cut groups passed at d64 in 1.845 seconds at 75.3 MiB. '
            + link('Induction mismatch and eight bounded results', rel(FP_EXP_INDUCTION_REPORT))
        )
    if FP_EXP_MIN_REPORT.is_file():
        bmc_updates.append(
            'FP EXP preservation can allow a same-address write at c0. Original RF write-through lets c2 see the post-write value, so the protected interval starts at c1. '
            'The only PDR run of the reduced control obligation reached the limit at 28.002 seconds with no OOM. Control and whole-chip outcomes remain open. '
            + link('Minimal obligation and original readback timing', rel(FP_EXP_MIN_REPORT))
        )
    if (FP_PRESERVE_RECEIVED / 'd24/outcome.tsv').is_file() and FP_PRESERVE_PREFIX_AUDIT.is_file():
        bmc_updates.append(
            'The first d24 query of the common FP ADD/SUB/MAX/MUL preservation prefix matches local SUB, and the original cover returned PROVED. '
            'Opus ruled out original-chip feasibility because received=1 and v_s_out_valid=0 at #6. '
            'After correcting only that feedback, the second d24 original cover returned PROVED with a local MUL candidate at #6–9, '
            'in 4.67 seconds with a peak of 588,910,592 B and no OOM. '
            + link('Old SUB original CLI and VCD', rel(FP_PRESERVE_PREFIX / 'README.md')) + ' · '
            + link('Independent exclusion evidence', rel(FP_PRESERVE_PREFIX_AUDIT)) + ' · '
            + link('Second MUL original CLI, final, and VCD', rel(FP_PRESERVE_RECEIVED / 'README.md'))
        )
    if (FP_PRESERVE_FP_STALL / 'd24/outcome.tsv').is_file() and FP_PRESERVE_RECEIVED_AUDIT.is_file():
        bmc_updates.append(
            'Opus ruled out the second local trace because stall_req_from_fp=1 at #2 conflicts with original reset timing. '
            'After retaining the tightened received signal and restoring original registered FP stall timing, the third d24 original cover returned PROVED, '
            'with local MUL at #14–17 in 2.85 seconds, peaking at 594,030,592 B and with no OOM. '
            + link('Independent exclusion of the second trace', rel(FP_PRESERVE_RECEIVED_AUDIT)) + ' · '
            + link('Third original CLI, cycle timing, final, and VCD', rel(FP_PRESERVE_FP_STALL / 'README.md'))
        )
    if (FP_PRESERVE_MATRIX_CW / 'd24/outcome.tsv').is_file() and FP_PRESERVE_MATRIX_CW_AUDIT.is_file():
        limits = 'Original-chip feasibility of received and valid at #6 and of port_a still needs checking. '
        if FP_PRESERVE_WRITE_REDUCTION_AUDIT.is_file():
            limits = (
                'Opus ruled out the trace on the original chip. Reduction valid at #6 is earlier than the earliest possible #10. '
                'port_a at #7, #8, and #10 has no original-chip write source. '
                + link('Basis for the two exclusions', rel(FP_PRESERVE_WRITE_REDUCTION_AUDIT))
            )
            if (FP_PRESERVE_WRITE_REDUCTION / 'README.md').is_file():
                limits += ' · ' + link('Write request and nine-cycle reduction static mapping', rel(FP_PRESERVE_WRITE_REDUCTION / 'README.md')) + '. '
        bmc_updates.append(
            'The fourth d24 common preservation prefix original cover returned PROVED, with local ADD at #10–13. '
            'The VCD struct\'s high bits are x. port_a=1 at #7, #8, and #10 is inferred from the sole stall term at PC:169. '
            + limits
            + link('Opus review of original-chip constraints', rel(FP_PRESERVE_MATRIX_CW_AUDIT)) + ' · '
            + link('Fourth original CLI, final, and VCD', rel(FP_PRESERVE_MATRIX_CW / 'README.md'))
        )
    if FP_EXP_DECOMPOSITION.is_file():
        bmc_updates.append(
            'Local PDR proved old SFU/ALU drain for FP EXP preservation in 4.225 seconds, cgroup peak 22,339,584 B. '
            'The c21 destination isolation and late-window readback were derived cycle by cycle from the original RTL. Review of the combined lift and whole-chip antecedent continues. '
            + link('Three obligations and PDR evidence', rel(FP_EXP_DECOMPOSITION))
        )
        if FP_EXP_C21.is_file():
            bmc_updates.append(
                'Independent c21 write-destination PDR for FP EXP preservation reached its limit at 55.007 seconds, with no property verdict and a peak of 113,405,952 B. '
                + link('Local CLI result', rel(FP_EXP_C21))
            )
    if (FP0_BMC / 'SUMMARY.txt').is_file():
        bmc_updates.append(
            'Official original-chip fp0 word-level BMC d5 passed nonvacuously in 100.991 seconds, with a peak of 2,067.24 MiB. '
            'The antecedent matches at #3/#4 and the consequent is at #5. Infinite original-chip extension remains to be proved. ' + link('Original configuration CLI, final, and resources', rel(FP0_BMC / 'SUMMARY.txt'))
        )
    if any(row['property'] == SCALAR_STARTUP + '.gp0__chip_zero' and row['verdict'] == 'refuted' for row in report_rows):
        bmc_updates.append(
            'GP0 is recorded as a counterexample under Leiqi\'s acceptance criteria. The original chip matches the antecedent at #43 and samples 0x1000 at #45. The previous d5 bounded pass is retained. '
            + link('Original-chip counterexample waveform', rel(GP0_PROGRAM / 'gp0.vcd')) + ' · '
            + link('Cycle-by-cycle review', rel(GP0_PROGRAM_AUDIT)) + ' · ' + link('Historical d5 evidence', rel(GP0_BMC / 'SUMMARY.txt'))
        )
    if (SUB_OBLIGATIONS / 'README.md').is_file():
        sub_note = 'Continue collecting evidence of the complete original-chip antecedent and extension. '
        if (SUB_PROGRAM / 'window.tsv').is_file():
            sub_note = ('Directed original-chip simulation matches the complete antecedent at #144–154, writes gp3=0 at #151, and reads 0x91 at both #149/#155. '
                        '#175→#176 is a candidate simulation back edge. '
                        + link('Original-chip cycle-by-cycle inputs, property samples, and waveform', rel(SUB_PROGRAM / 'README.md')) + ' · ')
        if SUB_LIFT_AUDIT.is_file():
            sub_note += ('Independent review confirms local safety lifts to the whole chip. '
                         + link('Cycle-by-cycle review of the 24 guards', rel(SUB_LIFT_AUDIT)) + ' · ')
        bmc_updates.append(
            'Local writeback and readback safety are both proved for SUB preservation. Local readback antecedent certification reached the limit at 54.001 seconds, final unknown. '
            + sub_note + link('Original-event mapping and both finals', rel(SUB_OBLIGATIONS / 'README.md'))
        )
    if (FIRST_FILL / 'prediction-vs-observation.tsv').is_file():
        bmc_updates.append(
            'Original-chip simulations of STORE and SUB both trigger at #37–47 in the first fetch block and have equal consequent values at #48. STORE #68→#69 is a shorter candidate simulation back edge. '
            + link('First-block program, cycle-by-cycle samples, and waveform', rel(FIRST_FILL / 'README.md'))
        )
        if FIRST_FILL_STORE_SUB_AUDIT.is_file():
            bmc_updates.append(
                'Neon independently checked finite first-block triggering of STORE and SUB in the old sequence. #100→#101 comes from the old three-instruction ALU sequence. '
                'The simulation candidate for both STORE and standalone single-event SUB is #68→#69. '
                + link('Independent first-block review', rel(FIRST_FILL_STORE_SUB_AUDIT)) + ' · '
                + link('Single-event SUB evidence', rel(FIRST_FILL_G2 / 'README.md'))
            )
    if (STORE_FIXED / 'result.tsv').is_file():
        result, = rows(STORE_FIXED / 'result.tsv')
        bmc_updates.append(result['detail'] + '. ' + link('Native SMT2, phase logs, and quotas', rel(STORE_FIXED / 'README.md')))
    if STORE_TOTALITY_TRIAGE.is_file():
        bmc_updates.append(
            'EBMC independently reproduced the packed struct/bv, member, index/with, and combinational loop boundaries of the STORE totality check. Whole-chip totality remains to be proved. '
            + link('Independent backend triage', rel(STORE_TOTALITY_TRIAGE))
        )
    if STORE_SPEC16_REPORT.is_file():
        bmc_updates.append(
            'EBMC Spec16 statically simplified the STORE query with fixed #68→#69. The prefix before check-sat shrank by 0.52780%, '
            'with all 21,624 state equalities retained verbatim. The native footer missed 33,966 free symbols, and a supplemental read table was saved. '
            'This round did not solve the whole chip. '
            + link('Spec16 reduction and supplemental model read evidence', rel(STORE_SPEC16_REPORT))
        )
    if (INT_MEMORY_FIRST_FILL / 'results.tsv').is_file():
        mapping = ('Opus independently checked the A/B/C mapping. ' + link('Independent mapping', rel(INT_MEMORY_LIFT_AUDIT)) + ' · '
                   if INT_MEMORY_LIFT_AUDIT.is_file() else 'A/B/C awaits independent mapping review. ')
        if INT_MEMORY_LOCAL_RESULTS.is_file():
            mapping += ('The three local main safety results are proved and compose into whole-chip unbounded main safety. A and C antecedent certification reached the limit at 119.002 seconds and 119.001 seconds, '
                        'with final unknown. B was certified in 2.402 seconds, final proved. '
                        + link('Single-run proofs and original finals', rel(INT_MEMORY_LOCAL_INPUTS / 'README.md')) + ' · ')
        elif (INT_MEMORY_LOCAL_INPUTS / 'README.md').is_file():
            mapping += 'The three local monitors were statically elaborated and await solver scheduling. ' + link('Local inputs', rel(INT_MEMORY_LOCAL_INPUTS / 'README.md')) + ' · '
        bmc_updates.append(
            'STORE/LOAD same-address readback matches at #37–47. The #43 write and #45 read both use physical SRAM word 5. '
            'Both LOAD address stages align at #46 with same-cycle RF port 1 write-through. The consequent compares equal at #48. The all-zero result counts as a finite trace, with #64→#65 a simulation candidate. '
            + mapping
            + link('Complete inputs, samples, and VCD', rel(INT_MEMORY_FIRST_FILL / 'README.md')) + ' · '
            + link('Static split', rel(INT_MEMORY_LOCAL_REPORT))
        )
    if (FIRST_FILL_ADD_FORWARD / 'results.tsv').is_file():
        bmc_updates.append(
            'Dependent ADD forwarding candidate F matches at #37–46. The first ADD forwards to port 1 at #44, and port 2 retains its original value. '
            'The second ADD writes gp4 at #45 with same-cycle RF write-through, and the consequent compares equal at #47. The all-zero result counts as a finite trace, with #64→#65 a simulation candidate. '
            + link('Cycle-by-cycle evidence and follow-up data projection boundary', rel(FIRST_FILL_ADD_FORWARD / 'README.md'))
        )
    if (ADD_FORWARD_RESULTS / 'proof-results.tsv').is_file():
        control, data = rows(ADD_FORWARD_RESULTS / 'proof-results.tsv')
        bmc_updates.append(
            f"Dependent ADD forwarding control and data main safety were {control['main_safety']} and {data['main_safety']}, respectively. "
            f"The original finals were {control['final']} and {data['final']}, respectively. "
            + link('Two single-run proofs and antecedent phases', rel(ADD_FORWARD_RESULTS / 'README.md')) + ' · '
            + link('Independent review of the 38 handoff facts', rel(ADD_FORWARD_LIFT_AUDIT))
        )
    if (ADDR2_FIRST_FILL / 'M/results.tsv').is_file():
        bmc_updates.append(
            'Q\'s PASS_ADDR_2 antecedent and M\'s two COMP_ADDR_2 antecedents each match once at #41–47. At #48, Q and M give 0/7 and 5/7 respectively. '
            'The candidate simulation back edges are #66→#67 and #68→#69, respectively. '
            + link('Original-chip cycle-by-cycle inputs and VCD', rel(ADDR2_FIRST_FILL / 'README.md')) + ' · '
            + link('Independent Q resampling', rel(PASS_ADDR2_AUDIT), replay_sections[rel(PASS_ADDR2_AUDIT)][1]) + ' · '
            + link('Independent M resampling', rel(COMP_ADDR2_AUDIT), replay_sections[rel(COMP_ADDR2_AUDIT)][1])
        )
    if (ADDR2_OBLIGATIONS / 'proof-results.tsv').is_file() and ADDR2_LIFT_AUDIT.is_file():
        bmc_updates.append(
            'The three local main safety checks for PASS_ADDR_2 and COMP_ADDR_2 address and data are proved. Independent review confirms they lift to unbounded main safety of the original properties. '
            'Antecedent certification reached its limits at 119.002, 119.001, and 119.001 seconds respectively. All three finals were unknown, with no OOM. '
            + link('Three original finals and resources', rel(ADDR2_OBLIGATIONS / 'README.md')) + ' · '
            + link('Opus projection lifting review', rel(ADDR2_LIFT_AUDIT))
        )
    if (LOAD_OBLIGATIONS / 'README.md').is_file():
        bmc_updates.append(
            'LOAD preservation writeback final proved. Readback main safety proved, antecedent certification reached the limit at 119.001 seconds, final unknown. '
            'Opus independently checked 23/23 handoff facts and the finite original-chip VCD at #37–47. The zero value of uninitialized SRAM applies only to this trace. '
            + link('Both finals and local obligations', rel(LOAD_OBLIGATIONS / 'README.md')) + ' · '
            + link('Independent review', rel(LOAD_LIFT_AUDIT))
        )
    for names, run in (('G1 ADD/LUI', FIRST_FILL_G1), ('G2 SUB/ADDI', FIRST_FILL_G2)):
        if (run / 'results.tsv').is_file():
            bmc_updates.append(
                f'Each {names} single-event first-block simulation matches at #37–47. The consequent compares equal at #48, and #68→#69 is a simulation back-edge candidate. '
                + link('Actual inputs, samples, and waveform', rel(run / 'README.md'))
            )
    if (ADDI_OBLIGATIONS / 'README.md').is_file():
        lift = ''
        if ADDI_LIFT_AUDIT.is_file():
            lift += ('Neon independently checked 24 cycle-by-cycle handoff facts. Whole-chip unbounded safety holds. '
                     + link('Independent lifting review', rel(ADDI_LIFT_AUDIT)) + ' · ')
        if ADDI_OPUS_AUDIT.is_file():
            lift += ('Opus\'s independent resampling confirms the original-chip match at #37–47 and consequent at #48. '
                     + link('Independent finite trigger verification', rel(ADDI_OPUS_AUDIT)) + ' · ')
        bmc_updates.append(
            'Both ADDI preservation local main safety checks are proved. Writeback final proved, local readback antecedent certification reached the limit at 114.001 seconds, final unknown. '
            'Serial time 114.198 seconds, peak 189.03 MiB. ' + lift
            + link('Both obligations, original SVA mapping, and finals', rel(ADDI_OBLIGATIONS / 'README.md'))
        )
    if (LOOP_START_OBLIGATIONS / 'README.md').is_file():
        lift = ('Opus independently checked 24 cycle-by-cycle handoff facts. Whole-chip unbounded safety holds. '
                + link('Independent lifting review', rel(LOOP_START_LIFT_AUDIT)) + ' · ' if LOOP_START_LIFT_AUDIT.is_file()
                else 'Cycle-by-cycle lifting and strict original-model extension still need review. ')
        timeout = '119.001' if LOOP_START_LIFT_AUDIT.is_file() else '119'
        bmc_updates.append(
            f'Both LOOP_START preservation local main safety checks are proved. Writeback final proved, local readback antecedent certification reached the limit at {timeout} seconds, final unknown. '
            'The first original-chip block matches the complete antecedent at #37–47 and gives equal consequent values at #48. #68→#69 is a candidate simulation back edge. ' + lift
            + link('Both obligations, whole-chip waveform, and candidate back edge', rel(LOOP_START_OBLIGATIONS / 'README.md'))
        )
    if (LOOP_END_OBLIGATIONS / 'README.md').is_file():
        lift = ('Opus independently reviewed the 24 handoff facts and confirmed they lift to whole-chip unbounded safety. This original-chip layout had 0 complete antecedent matches. '
                + link('Independent lifting and original-chip sampling review', rel(LOOP_END_LIFT_AUDIT)) + ' · ' if LOOP_END_LIFT_AUDIT.is_file()
                else 'The complete original-chip antecedent and cycle-by-cycle lifting still need review. ')
        timeout = '119.001' if LOOP_END_LIFT_AUDIT.is_file() else '119'
        bmc_updates.append(
            f'Both LOOP_END preservation local main safety checks are proved. Writeback final proved, readback antecedent certification reached the limit at {timeout} seconds, final unknown. ' + lift
            + link('Both obligations and original SVA mapping', rel(LOOP_END_OBLIGATIONS / 'README.md'))
        )
    if (MUL_OBLIGATIONS / 'README.md').is_file():
        lift = ('The 25 cycle-by-cycle handoff facts passed independent review. Whole-chip unbounded safety is proved. '
                + link('Independent lifting review', rel(MUL_LIFT_AUDIT)) + ' · ' if MUL_LIFT_AUDIT.is_file()
                else 'The 25 cycle-by-cycle handoff facts await independent review. ')
        bmc_updates.append(
            'Local MUL preservation writeback isolation final proved and readback main safety proved. Local readback antecedent certification reached the limit at 119.001 seconds, '
            'final unknown. ' + lift
            + link('Original commands, cycle-by-cycle handoff, and both finals', rel(MUL_OBLIGATIONS / 'README.md'))
        )
    if (FIRST_FILL_MUL / 'results.tsv').is_file():
        bmc_updates.append(
            'The MUL original-chip single-event first block matches the complete antecedent at #37–47. The MUL path writes gp3 at #44, and the consequent compares equal at #48. '
            '#68→#69 is a candidate simulation back edge. '
            + link('Complete inputs, cycle-by-cycle sampling, and waveform', rel(FIRST_FILL_MUL / 'README.md'))
        )
    if (FIRST_FILL_LOOP_END / 'results.tsv').is_file():
        bmc_updates.append(
            'Directed LOOP_END preservation replay completes a real loop exit. First PASS at #57 and LOOP_DEC at #59. An FP stall delays the second PASS from the required #63 to #67, so the complete antecedent does not match. '
            + link('Original-chip cycle-by-cycle inputs, window, and waveform', rel(FIRST_FILL_LOOP_END / 'README.md'))
        )
    if (FIRST_FILL_LOOP_END_A / 'results.tsv').is_file():
        bmc_updates.append(
            'LOOP_END candidate A changes only the D payload at #10, making #47 issue PASS. Stalls remain at #59–62, with no PASS at #63 and 0 complete original antecedent matches. '
            'The two in-flight MAX operations come from the repeated dispatch of word[7] at #48/#55. '
            + link('Single candidate A replay', rel(FIRST_FILL_LOOP_END_A / 'README.md')) + ' · '
            + link('Dispatch-source correction', rel(LOOP_END_LAYOUT_AUDIT))
        )
    if (VECTOR_EXP_G5 / 'replay.tsv').is_file():
        bmc_updates.append(
            'Vector EXP single-lane word-level BMC at depth 17 reproduced the local counterexample in 9.683 seconds. At cycle 17, valid=1, actual 0x5fe, reference 0x3df. '
            + link('Original property, local waveform, and cycle-by-cycle TSV', rel(VECTOR_EXP_CUT_REPORT))
        )
    vector_replays = vector_exp_top_replays()
    if vector_replays:
        exp = next(row for row in report_rows if row['property'] == VECTOR_EXP)
        if exp['verdict'] == 'refuted' and choices.get('6') == 'a':
            closeout = ('Neon\'s independent review passed. Recorded as a whole-chip counterexample under item 6a. Native SVA strict certification and infinite extension were not obtained. '
                        + link('Independent wiring review', rel(VECTOR_EXP_TOP_AUDIT)) + ' · '
                        + link('Exact rerun waveform', exp['waveform']) + ' · ')
        else:
            closeout = 'Finite simulation evidence collected. Whole-chip outcome pending. '
        bmc_updates.append('Vector EXP ' + vector_exp_top_detail(vector_replays) + closeout
                           + link('Cycle-by-cycle samples, top-level inputs, and VCDs for both runs', rel(VECTOR_EXP_TOP_REPORT)))
    for mode, case, attempt in masked_reduction_replays():
        reduction = next(row for row in report_rows if row['property'] == attempt['property'])
        if reduction['verdict'] == 'refuted' and reduction['work_status'] == 'Recorded under item 6a':
            closeout = ('Independent review passed. Recorded as a whole-chip counterexample under item 6a. Strict certification and infinite extension were not obtained. '
                        + link('Independent review', reduction['alternative_evidence']) + ' · ')
        else:
            closeout = 'Retain finite simulation and independent review status. '
        bmc_updates.append(f'Vector {mode.upper()} ' + masked_reduction_detail(attempt) + closeout
                           + link('Original window, nine slots, and complete top-level inputs', rel(VECTOR_REDUCTION_MASKED_REPORT)) + ' · '
                           + link('Waveform', rel(case / 'replay.vcd')))
    if any(r['work_status'] in ('Quantifier parsing unblocked. Official solver verdict awaits acceptance', 'Yices reached the limit. Original property pending') for r in report_rows):
        bmc_updates.append(
            'The unchanged Vector EXP d27 export with pinned EBMC Spec 13 revision f3b352c9 produced a quantifier-free formula in 68.74 seconds at 1,840,960 KiB. '
            'Yices parsed it independently in 27.46 seconds at 1,316,524 KiB. '
            + (spec13_timeout(VECTOR_SPEC13_EXP) or 'The official query reached solving. Property verdict awaits acceptance') + '. '
            + link('Export audit', rel(VECTOR_SPEC13_EXP / 'export.audit'))
            + ' · ' + link('Independent parsing', rel(VECTOR_SPEC13_EXP / 'parse.log'))
            + ' · ' + link('Official query log', rel(VECTOR_SPEC13_EXP / 'solve.log'))
        )
        if VECTOR_SPEC13_REBASED_GATE.is_file():
            gate = VECTOR_SPEC13_REBASED_GATE.read_text()
            assert 'All tests passed (4760 assertions in 118 test cases)' in gate
            assert gate.count('same timeout output after removing the version line') == 3
            bmc_updates.append(
                'Delivery candidate 37e36f7e passed 118 unit tests, 4,760 assertions, and 12 regression groups. The three CVC5 timeouts match the latest parent. '
                + link('Delivery gate audit', rel(VECTOR_SPEC13_REBASED_GATE))
            )
        elif VECTOR_SPEC13_GATE.is_file() and 'All tests passed (4760 assertions in 118 test cases)' in VECTOR_SPEC13_GATE.read_text():
            bmc_updates.append(
                'The Spec 13 candidate passed 118 unit tests, 4,760 assertions, and 12 regression groups. The two known 120-second CVC5 timeouts match the parent. '
                + link('Gate audit', rel(VECTOR_SPEC13_GATE))
            )
        if VECTOR_SPEC13_REBASE.is_file():
            bmc_updates.append(
                'The Spec 13 patch was replayed onto the Spec 14 release baseline. EXP d27 retains trial revision f3b352c9. '
                'SUM/MAX d35 run in sequence with delivery candidate 37e36f7e. The small example agrees. '
                + link('Binaries and controls for both versions', rel(VECTOR_SPEC13_RELEASE))
            )
        for name, run in (('SUM', VECTOR_SPEC13_SUM), ('MAX', VECTOR_SPEC13_MAX)):
            timeout = spec13_timeout(run)
            if timeout:
                bmc_updates.append(
                    f'Vector {name} d35 with 37e36f7e exported a quantifier-free formula and passed Yices parsing. {timeout}. '
                    + link('Solver timing', rel(run / 'solve.time')) + ' · ' + link('Peak resource use', rel(run / 'solve.memory.peak'))
                )
    if all((G1_PROGRAMS / op / 'max-fp/result.txt').is_file() for op in ('add', 'lui')):
        g1_note = 'Continue collecting evidence for local safety and infinite original-chip extension. '
        if G1_OBLIGATIONS_REPORT.is_file():
            g1_note = ('Word-level inductive safety proofs are available for writeback isolation and readback isolation. The readback Crisp antecedent certification reached its limit at 44.001 seconds. '
                       'Continue collecting evidence for independent lifting and infinite original-chip extension. ' + link('Four measurements and cycle-by-cycle obligations', rel(G1_OBLIGATIONS_REPORT)))
        if G1_LIFT_AUDIT.is_file():
            g1_note = ('Independent review confirms the 24 guards for the writeback and readback obligations are identical cycle by cycle. Both whole-chip unbounded safety results hold. '
                       'Infinite original-chip extension awaits certification. Prioritize reusing STORE\'s program-shortening approach. '
                       + link('Lifting review', rel(G1_LIFT_AUDIT)))
        bmc_updates.append(
            'G1 ADD/LUI both match their finite antecedents at #144–154 under the original fetch and TileLink. Both write gp3 at #151 and read gp1 twice. '
            + g1_note
            + link('ADD cycle-by-cycle verification', rel(G1_PROGRAMS / 'add/max-fp/result.txt'))
            + ' · ' + link('LUI cycle-by-cycle verification', rel(G1_PROGRAMS / 'lui/max-fp/result.txt'))
        )
    if PV_CONE_REPORT.is_file():
        pv_proved = any(row['property'] == 'plena_kinds_chip_l1_spec.pv_prefetch_valid_reset' and row['verdict'] == 'proved'
                        for row in report_rows)
        pv_note = ('Independent review confirms the original wiring lifts. Reuse the strict antecedent loop from the same wrapper and record whole-chip unbounded safety. ' if pv_proved
                   else 'The strict loop from the same wrapper certifies the original-chip antecedent. Lifting review of the actual cut points is assigned. ')
        bmc_updates.append(
            'PDR proved the small vector prefetch valid cone of three original register_slice instances, precision selection, and join2 in 0.03 seconds at 17,640 KiB. '
            + pv_note + link('Cut-point result and original-chip wiring', rel(PV_CONE_REPORT))
        )
    lines.extend([
        '',
        decision_note,
        *(('Pending review schedule · ' + checkpoint,) if any(row['verdict'] == 'pending' for row in report_rows) else ()),
        '',
        f'The older Crisp c82f61c whole-chip depth 20 run passed {legacy} properties, recorded in the per-property TSV. ',
        '',
        '## Historical runs and evidence',
        '',
        f'- {main_path}In the older whole-design evidence, the first diagnostic was unsupported SVA→Büchi for 53 properties and unsupported IC3 transition constraints for 34. {link("Schedule and resources", "docs/spec/44-plena-original-spec-completion.md")} · {link("Long-term per-property TSV", "docs/ref/plena-original-spec.tsv")} · {link("Spec 27 audit", rel(NEON / "spec44_chip87_audit.tsv"))}',
        f'- EBMC Spec 39 release fd5ef342 reduced the nontrivial constraints in unchanged int_memory from 172 to 0. Crisp #54 merged into main ffe177fe. Independent replay of the original configuration confirms IC3 no longer rejects the constraints. The original property still fails SVA conversion. The short Spec 43 reproduction was handed to EBMC. {link("EBMC gate and constraint results", "docs/ref/ebmc-spec39-disjoint-drivers.md")} · {link("Small SVA example", "experiment/crisp-engineer-sol1-high/spec43/variants/min-sequence-disable.sv")}',
        f'- The first official whole-chip BMC round finished. Neon refreshed the non-CSR wrappers with 8c9c1135. sol2 filled in CSR and late triggers with #48. preserve is still vacuous at depth 30, and the historical witness came from a free-input local model. Unchanged Vector EXP d27 and SUM/MAX d35 export the same sole forall verbatim. It comes from the all-zero default array for $past on a two-dimensional packed vector. Yices rejects that forall in QF_AUFBV{vector_plan} {link("EBMC three-target quantifier reproduction", "docs/ref/ebmc-spec44-yices-quantifier.md")} · {link("Live non-CSR ledger", "docs/ref/evidence/spec44-chip/8c9c1135-fe6f8ac1-63d083f9f46e/per_property_results.tsv")} · {link("CSR and late-trigger evidence", "docs/ref/spec44-plena-csr-late-trigger.md")}',
        *(('- ' + pdr_queue_note,) if pdr_queue_note else ()),
        *(('- ' + spec43_trial_note,) if spec43_trial_note else ()),
        *(('- ' + official_note,) if official_note else ()),
        *('- ' + update for update in bmc_updates),
        '',
        '## Three properties with two consecutive reset cycles',
        '',
        ('Word-level k-induction k=4 proved unbounded safety for all three properties in the original single-cycle cold-start configuration. The auxiliary kind query proved the antecedent unreachable. '
         if approved else 'BMC recorded a bounded pass through d10 in the original single-cycle cold-start configuration. ')
        + 'This configuration raises rst at #0 and keeps it low from #1 onward. ' + link('Reset semantics', 'docs/spec/18-salt-reset-input.md', 17),
        '',
    ])
    lookup = {r['property']: r for r in report_rows}
    for prop in sorted(RESET):
        row = lookup[prop]
        lines.append(f"- {prop.rsplit('.', 1)[1]}. {link('Official Crisp evidence', row['evidence'])}")
    if (CSR_RESET_CONTRAST / 'VERSIONS_AND_RESULT.txt').is_file():
        lines.extend([
            '',
            'The independent two-cycle reset control retains the three original assertions and additionally constrains rst high at #0 and #1 and low from #2 onward. '
            'All three passed Crisp #55 word-level d4 in 53.47 seconds with a cgroup peak of 1,718.01 MiB. '
            'Independent waveform checks confirm that the two-cycle antecedent completes at #1 and the three register groups have the same values at #2 and #1. '
            + link('Two-cycle control configuration, version, and results', rel(CSR_RESET_CONTRAST / 'VERSIONS_AND_RESULT.txt'))
            + ' · ' + link('Cycle-by-cycle waveform verification', rel(CSR_RESET_CONTRAST / 'vcd_cycle_check.txt')),
        ])
    lines.extend([
        '',
        '## Five late triggers',
        '',
        'Early d20 results were vacuous. The historical cover uses the original |=> with the consequent replaced by rst. Its recorded cycle includes the next-cycle consequent sample. ',
        '',
        'The unchanged Preserve depth 30 check remains vacuous. The historical local witness sets reduction output valid at cycle 1. At the same cold-start cycle the whole chip returns UNSAT for 1 and SAT for 0. Exact replay of all original witness values at cycles 1–7 is also UNSAT. Reachability of the complete antecedent at a deeper bound still needs checking. ' + link('Preserve control and cycle-by-cycle evidence', 'docs/ref/spec44-preserve-witness-context.md'),
        '',
        '| Original target | Historical cover cycle | Planned depth | Current whole-chip result | Evidence |',
        '| --- | ---: | ---: | --- | --- |',
    ])
    for prop, (hit, bound) in LATE.items():
        row = lookup[prop]
        status = LABELS[row['verdict']]
        if row['verdict'] == 'passed':
            status += f" through d{row['depth']}"
        elif row['verdict'] == 'pending' and 'Yices rejects' in row['detail']:
            status += f" · d{row['depth']} query limited by Yices quantifier support"
        lines.append(f"| {prop.split('.', 1)[1]} | {hit} | {bound} | {status} | {link('Official Crisp', row['evidence'])} |")
    lines.extend(['', f'[Historical cover and official vacuous checks]({ROOT}/docs/ref/spec21-buechi-integration.md)', ''])
    lines.extend([
        '## Whole-chip properties',
        '',
        '| Wrapper | Original assertion | Current status | vacuous | Evidence | Next step | ETA (UTC) |',
        '| --- | --- | --- | --- | --- | --- | --- |',
    ])
    lines.extend(table_line(row, replay_sections) for row in report_rows)
    lines.append('')
    return '\n'.join(lines)


def read_approved_ledger():
    with LEDGER.open(encoding='utf-8', newline='') as source:
        reader = csv.DictReader(source, delimiter='\t', strict=True)
        fields = reader.fieldnames or []
        if (len(fields) != 25 or len(set(fields)) != 25 or fields[6:9] != ['verdict', 'depth', 'vacuous']
                or not {'scope', 'property'} <= set(fields)):
            raise ValueError(f'{LEDGER}: expected the 25-column PLENA ledger')
        data = list(reader)
    if any(None in row or None in row.values() or not row['property'] for row in data):
        raise ValueError(f'{LEDGER}: malformed PLENA ledger row')
    by_property = {row['property']: row for row in data}
    if len(data) != 87 or len(by_property) != 87 or any(row['scope'] != 'chip' for row in data):
        raise ValueError(f'{LEDGER}: expected 87 distinct PLENA chip properties')
    for row in data:
        context = f"{LEDGER}: {row['property']}"
        if row['verdict'] not in LABELS:
            raise ValueError(f"{context}: invalid ledger verdict {row['verdict']!r}")
        validate_vacuity(row['vacuous'], context)
        normalize_ledger_labels(row)
    return data, by_property


def normalize_ledger_labels(row):
    row['vacuous'] = normalize_ledger_vacuity(row['vacuous'])
    for field in ('reset', 'next_action', 'eta_utc', 'work_status'):
        row[field] = LEGACY_LEDGER_LABELS.get(row[field], row[field])


def refresh_approved_ledger(choices):
    # The published ledger retains verified rows after short-lived run artifacts are removed.
    data, by_property = read_approved_ledger()
    record_retained_triggers(by_property)
    record_approved_bookings(by_property)
    other_results(by_property)
    record_retained_triggers(by_property)
    ext_ready = by_property['ext_20260801_spec.ext_r8_ready_when_requesting']
    if ext_ready['alternative_evidence'] and not (ROOT / ext_ready['alternative_evidence']).is_file():
        ext_ready['alternative_evidence'] = rel(SPEC27_LIFT_REPORT)
    write_approved_ledger(data, choices)


def write_approved_ledger(data, choices):
    for row in data:
        normalize_ledger_labels(row)
        assert row['verdict'] in LABELS, row
        for key in ('source', 'salt', 'evidence', 'other_evidence', 'waveform', 'alternative_evidence'):
            if row[key]:
                assert (ROOT / row[key]).is_file(), (key, row['property'], row[key])
        for key, value in row.items():
            row[key] = value.replace('\u7a7a' '\u6d1e', 'vacuous')
    stamp = report_stamp()
    observations = sorted(chip_observations(), key=lambda item: item[1])
    common_cover = next(rows(INT_COMMON_COVER), None) if INT_COMMON_COVER.is_file() else None
    if common_cover and common_cover['stopped'] != 'cover timeout':
        common_cover = None
    doc = markdown(data, stamp, observations, official_int_memory(), common_cover, int_cover_timeouts(), '', choices)
    write_outputs(data, doc, stamp)


def main():
    choices = {row['item']: row['choice'] for row in rows(PROJECT_DECISIONS)} if PROJECT_DECISIONS.is_file() else {}
    approved = choices.get('7') == 'approved' and choices.get('8') == 'approved'
    if ARGS and (ARGS.evidence_dir or ARGS.manual_updates):
        if not approved:
            raise ValueError('import requires the current approved PLENA ledger and decisions')
        data, by_property = read_approved_ledger()
        if ARGS.verified_outcomes:
            other_results(by_property)
        for directory in ARGS.evidence_dir:
            import_directory(by_property, directory, ROOT)
        if ARGS.manual_updates:
            apply_annotations(by_property, ARGS.manual_updates, ROOT)
        write_approved_ledger(data, choices)
        return
    if approved:
        refresh_approved_ledger(choices)
        return
    data = list(chip_rows())
    assert len(data) == 87 and all(row['scope'] == 'chip' for row in data)
    assert len({row['property'] for row in data}) == len(data)
    by_property = {r['property']: r for r in data}
    record_spec27_lift_review(by_property)
    observations = sorted(chip_observations(), key=lambda item: item[1])
    apply_chip_observations(by_property, observations)
    vector_crosscheck(by_property)
    priority_pdr_queue(by_property)
    prepared_vector_queue(by_property)
    other_results(by_property)
    record_r4_interrupt(by_property)
    record_spec43_trial(by_property)
    memory_pdr = official_int_memory()
    record_official_int_memory(by_property, memory_pdr)
    common_cover = next(rows(INT_COMMON_COVER), None) if INT_COMMON_COVER.is_file() else None
    if common_cover and common_cover['stopped'] != 'cover timeout':
        common_cover = None
    cover_timeouts = int_cover_timeouts()
    record_int_windows(by_property, common_cover, cover_timeouts)
    record_fp_windows(by_property)
    record_kinds_handoff(by_property)
    record_split_handoffs(by_property, observations)
    record_short_tail_witnesses(by_property)
    record_tail_closeout(by_property)
    record_pm_pdr_trial(by_property)
    choices = apply_project_decisions(by_property)
    record_r4_vcd(by_property, choices)
    record_reset_contrast(by_property)
    record_csr_kind(by_property)
    record_local_pdr_attempts(by_property)
    record_fp0_cut(by_property)
    record_gp0_evidence(by_property)
    record_store_cut(by_property)
    record_scalar_memory_and_forwarding(by_property)
    record_fp_preserve_prefix(by_property)
    record_addr2_first_fill(by_property)
    record_load_preserve(by_property)
    record_g1_programs(by_property)
    record_sub_obligations(by_property)
    record_addi_first_fill(by_property)
    record_loop_obligations(by_property, 'loop_start', LOOP_START_OBLIGATIONS)
    record_loop_obligations(by_property, 'loop_end', LOOP_END_OBLIGATIONS)
    record_mul_obligations(by_property)
    record_shared_rst_lasso(by_property)
    record_exp_repeat_release(by_property)
    record_pwrite_lasso(by_property)
    record_ext_r8_evidence(by_property)
    if (REF.parent / 'ebmc/13-yices-packed-past.md').is_file():
        for prop in VECTOR_LATE_QUANTIFIER:
            row = by_property[prop]
            if row['verdict'] == 'pending':
                row['next_action'] = f"Wait for EBMC Spec 13 Yices encoding to pass the small-case gate, then schedule an official original-model rerun at depth {row['depth']}"
    record_spec13_vector_exp(by_property)
    record_vector_exp_g5(by_property)
    record_vector_exp_top(by_property, choices)
    record_vector_sub_and_reci(by_property, choices)
    record_vector_sub_vf(by_property)
    record_vector_add_mul(by_property)
    record_vector_operand_sweep(by_property)
    record_add_int_chip_refutation(by_property, choices)
    record_scalar_gp0_forwarding(by_property, choices)
    record_loop_zero_refutation(by_property, choices)
    record_decision_seven_witnesses(by_property)
    if VECTOR_SPEC13_REBASE.is_file():
        assert 'f3b352c9 = 1:  37e36f7e' in VECTOR_SPEC13_REBASE.read_text()
        for prop in VECTOR_LATE_QUANTIFIER - {VECTOR_EXP}:
            row = by_property[prop]
            if row['verdict'] == 'pending':
                row['next_action'] = 'Wait for unchanged EXP solving to finish, then rerun unchanged d35 serially with pinned delivery candidate 37e36f7e'
                row['alternative_evidence'] = rel(VECTOR_SPEC13_RELEASE)
                is_sum = prop.endswith('.v_red_sum__chip_reduction_result')
                run = VECTOR_SPEC13_SUM if is_sum else VECTOR_SPEC13_MAX
                if (run / 'parse.rc').is_file() and (run / 'parse.rc').read_text().strip() == '0':
                    assert (run / 'export.audit').read_text().split() == ['quantifier_lines', '0', 'check_sat', '1']
                    timeout = spec13_timeout(run)
                    row['detail'] += '. Unchanged d35 with 37e36f7e exported a quantifier-free formula and passed Yices parsing'
                    row.update(next_action='Check the unchanged d35 solver result', other_evidence=rel(run / 'export.audit'))
                    if timeout:
                        row['detail'] += '. ' + timeout
                        row.update(work_status='Yices reached the limit. Original property pending', other_evidence=rel(run / 'solve.time'),
                                   next_action='Retain timeout and quantifier-removal evidence, then review the original local safety obligations')
                elif (run / 'ebmc.version').is_file():
                    row.update(work_status='The unchanged d35 run with the delivery candidate has started', next_action='Check unchanged d35 export, parsing, and solver result',
                               other_evidence=rel(run / 'ebmc.version'))
    record_masked_reduction(by_property, choices)
    now = dt.datetime.now(dt.timezone.utc)
    checkpoint = update_review_schedule(data, now, choices)
    record_fp_prefix_proofs(by_property)
    record_local_pdr_starts(by_property, now)
    record_pm_witness_start(by_property, now)
    fp0 = by_property[FLOAT_ZERO]
    fp0_veval_audit = REF / 'evidence/spec27/fp0-veval-basecase-opus.md'
    assert fp0_veval_audit.is_file(), fp0_veval_audit
    fp0['detail'] = fp0['detail'].rstrip('. \u3002') + (
        '. The veval 11-15 whole-chip KI refuted result is a base-case counterexample on an older PLENA revision '
        '(regfile_2p1w read forwarding lacks the waddr!=0 guard, so f0 reads a forwarded free SRAM value). '
        f'Cycle-by-cycle replay on original chip bab29dba does not reproduce it, which agrees with the d5 pass in this ledger. Evidence {rel(fp0_veval_audit)}'
    )
    record_retained_triggers(by_property)
    for row in data:
        for key in ('source', 'salt', 'evidence', 'other_evidence', 'waveform', 'alternative_evidence'):
            if row[key]:
                assert (ROOT / row[key]).is_file(), (key, row['property'], row[key])
        if row['verdict'] == 'proved':
            assert all(row[key] for key in ('engine', 'wall_s', 'peak_kib', 'crisp_sha', 'ebmc_sha')), row
        assert row['next_action'] and row['eta_utc'], row
    stamp = report_stamp(now)
    doc = markdown(data, stamp, observations, memory_pdr, common_cover, cover_timeouts, checkpoint, choices)
    write_outputs(data, doc, stamp)


def report_stamp(now=None):
    if ARGS and ARGS.stamp:
        return ARGS.stamp
    return (now or dt.datetime.now(dt.timezone.utc)).strftime('%Y-%m-%d %H:%M UTC')


def write_outputs(data, doc, stamp):
    for row in data:
        normalize_ledger_labels(row)
    distribution = vacuous_counts(data)
    assert all(row['verdict'] in LABELS for row in data)
    fields = [key for key in data[0] if key != 'vacuous']
    fields.insert(fields.index('depth') + 1, 'vacuous')
    ledger, report = LEDGER, REPORT
    if ARGS and ARGS.output_dir:
        directory = ARGS.output_dir.resolve()
        ledger, report = directory / LEDGER.name, directory / REPORT.name
        if {ledger.resolve(), report.resolve()} & {LEDGER.resolve(), REPORT.resolve()}:
            raise ValueError('--output-dir must leave the input ledger and report intact')
    if ledger.resolve() == report.resolve():
        raise ValueError('ledger and report must use distinct paths')
    for dest in (ledger, report):
        if dest.exists() and not dest.is_file():
            raise ValueError(f'{dest}: expected a file')
    with ExitStack() as cleanup:
        staged = []
        for dest in (ledger, report):
            with NamedTemporaryFile(mode='w', encoding='utf-8', newline='', dir=dest.parent,
                                    prefix=f'.{dest.name}.', delete=False) as target:
                temporary = Path(target.name)
                cleanup.callback(temporary.unlink, missing_ok=True)
                if dest == ledger:
                    output = csv.DictWriter(target, fieldnames=fields, delimiter='\t', lineterminator='\n')
                    output.writeheader()
                    output.writerows(data)
                else:
                    target.write(doc.replace('\u7a7a' '\u6d1e', 'vacuous'))
            if dest.exists():
                temporary.chmod(dest.stat().st_mode & 0o777)
            staged.append((temporary, dest))
        for temporary, dest in staged:
            temporary.replace(dest)
    print(stamp, Counter((r['scope'], r['verdict']) for r in data))
    print('vacuous', distribution)


def refresh_csr_kind():
    data, by_property = read_approved_ledger()
    previous_counts = chip_counts_line(data)
    record_csr_kind(by_property)
    stamp = report_stamp()
    doc = REPORT.read_text()
    if previous_counts not in doc:
        previous_counts = previous_counts.replace('Whole chip', '\u6574\u82af\u7247', 1)
    assert doc.count(previous_counts) == 1, REPORT
    doc = doc.replace(previous_counts, chip_counts_line(data))
    doc, count = re.subn(r'(?m)^(?:Updated |\u66f4\u65b0\u4e8e )\S+ \S+ UTC', f'Updated {stamp}', doc)
    assert count == 1, REPORT
    for prop, row in by_property.items():
        if prop.startswith((CSR_RESET_NO, CSR_SET)):
            label = re.escape(prop.split('.', 1)[1])
            pattern = rf'(?m)^\| {CSR} \| \[{label}\]\([^\n]*$'
            doc, count = re.subn(pattern, lambda _: table_line(row, {}), doc)
            assert count == 1, prop
    write_outputs(data, doc, stamp)


if __name__ == '__main__':
    try:
        if ARGS.csr_kind:
            refresh_csr_kind()
        else:
            main()
    except (OSError, ValueError, csv.Error) as error:
        PARSER.exit(2, f'error: {error}\n')
