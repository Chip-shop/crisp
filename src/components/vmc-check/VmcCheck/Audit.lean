import VmcCheck.Counter
import VmcCheck.Sha256
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Axiom audit

The command below fails the build if *any* declaration of this project depends on an axiom other
than `propext`, `Classical.choice` and `Quot.sound`; in particular `sorryAx` and
`Lean.ofReduceBool` are excluded.  The `#print axioms` lines record the top-level theorems.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless m.getRoot == `VmcCheck || m.getRoot == `VmcProto do continue
    for n in d.constNames, info in d.constants do
      if let .axiomInfo _ := info then throwError "axiom declared: {n}"
      let bad := (← liftCoreM (collectAxioms n)).toList.filter (!allowed.contains ·)
      unless bad.isEmpty do throwError "{n} depends on {bad}"
      if let .thmInfo _ := info then theorems := theorems + 1
  logInfo m!"axiom audit passed: {theorems} theorems"

section
open VmcProto.TransSys VmcCheck VmcCheck.Aiger

-- Wave 1 theorems used below
#print axioms bmc_refutation_sound
#print axioms inductive_invariant_sound
#print axioms k_induction_with_inv_sound
#print axioms veval_local_proof_lifting_sound
#print axioms mcmillan_circular_ag_sound
#print axioms mcmillan_n_module_circular_ag_sound
-- AIGER semantics
#print axioms wf_exists
#print axioms wf_unique
#print axioms step_iff_functional
#print axioms noBad_iff_functional
#print axioms safe_iff_coreSV
-- file formats
#print axioms parseAag_encodes
#print axioms parseAig_sound
#print axioms isAig_unique
#print axioms parseCircuit_sound
#print axioms parseDimacs_encodes
#print axioms parseCnf_sound
-- refutations
#print axioms checkStep_sound
#print axioms checkLrat_sound
#print axioms Stream.run_sound
#print axioms Stream.checkFile_sound
#print axioms Stream.binTok_sound
#print axioms Stream.binTok_complete
#print axioms checkBlrat_unsat
#print axioms checkBlrat_format
#print axioms checkUnsat_sound
-- Tseitin encoding
#print axioms pathCnf_sat
#print axioms initObl_unsat_iff
#print axioms stepObl_unsat_iff
#print axioms safeObl_unsat_iff
#print axioms baseObl_unsat_iff
#print axioms kStepObl_sound
-- certificate checkers
#print axioms checkAigerCexIf_sound
#print axioms checkAigerCex_sound
#print axioms checkAigerCex_counterexample
#print axioms checkAigerIndCert_sound
#print axioms checkAigerKIndCert_sound
#print axioms checkSafetyCert_sound
#print axioms checkAigerHierCert_sound
#print axioms checkAigerCircCert_sound
-- N-node compositional certificates
#print axioms mcmillan_hop_sound
#print axioms extend_safe
#print axioms nodeSimObl_sound
#print axioms nodeNowObl_sound
#print axioms nodesLiftObl_sound
#print axioms checkPlacement_sound
#print axioms checkArgument_sound
#print axioms checkGlue_culprit
#print axioms checkNComposeCert_sound
-- cone-of-influence reduction
#print axioms Cone.agree
#print axioms checkCoiAbstraction_safe
#print axioms checkCoiProjection_safe
#print axioms checkCoiProjection_reach
#print axioms checkCoiProjection_cex
#print axioms coi_safe_iff
#print axioms mergeOk_safe
#print axioms checkCoiProjection_run
-- blame for a failed compositional proof
#print axioms Node.violated_iff
#print axioms checkViolatedIn_sound
#print axioms checkFirstFailure_sound
#print axioms FirstFailure.violatedIn
#print axioms checkComposeBlame_holds
#print axioms checkComposeBlame_sound
#print axioms checkCoiProjection_openRun
#print axioms Node.ViolatedIn.lift
#print axioms FirstFailure.lift
-- the executable's entry points
#print axioms verify_sound
#print axioms verify_sound_aig
#print axioms verifyCnf_sound
#print axioms verifyCoi_sound
#print axioms verifyBlame_sound
#print axioms verifyBlameCoi_sound
-- real circuits, checked by the kernel
#print axioms VmcCheck.Counter.counter_safe
#print axioms VmcCheck.Counter.buggy_unsafe
end
