import VmcCheck.Parse
import VmcCheck.NCompose
import VmcCheck.Coi
import VmcCheck.Blrat
import VmcCheck.Blame

/-!
# The verified entry point of `vmc-check`

`verify` maps the bytes of an AIGER file and an arbitrary (untrusted) certificate builder to a
verdict.  `verify_sound` is the theorem behind every `VERIFIED SAFE` and `VERIFIED UNSAFE` line
printed by the tool: it speaks about the circuit in that file and assumes nothing about the
certificate.  `verifyCnf_sound` is the counterpart for `VERIFIED UNSAT`.
-/

namespace VmcCheck

/-- A certificate for a verdict about one circuit. -/
inductive Job where
  | cex (w : Witness)
  | safety (c : SafetyCert)
  | hier (c : HierCert)
  | circ (c : CircCert)
  | compose (c : NComposeCert)
  /-- A certificate for the cone of influence `red`, which `c` relates to the circuit. -/
  | coi (red : Aiger) (c : CoiCert) (j : Job)

inductive Verdict where
  | verifiedSafe
  | verifiedUnsafe
  | verifiedUnsat
  /-- A circuit is safe if its reduction is; with `exact`, only then. -/
  | verifiedCoi (exact : Bool)
  | rejected (reason : String)
deriving Repr, DecidableEq

/-- Check a certificate. -/
def judge (a : Aiger) : Job → Verdict
  | .cex w => if checkAigerCex a w then .verifiedUnsafe else .rejected "counterexample check failed"
  | .safety c => if checkSafetyCert false a c then .verifiedSafe else
      .rejected "safety certificate check failed"
  | .hier c => if checkAigerHierCert a c then .verifiedSafe else
      .rejected "hierarchical certificate check failed"
  | .circ c => if checkAigerCircCert a c then .verifiedSafe else
      .rejected "circular certificate check failed"
  | .compose c => if checkNComposeCert a c then .verifiedSafe else
      .rejected "compositional certificate check failed"
  | .coi red c j =>
    if checkCoiAbstraction a red c then
      match judge red j with
      | .verifiedUnsafe => if checkCoiProjection a red c then .verifiedUnsafe else
          .rejected "the reduction is not exact, so counterexamples do not carry over"
      | v => v
    else .rejected "cone of influence check failed"

theorem judge_safe {a : Aiger} {j : Job} (h : judge a j = .verifiedSafe) : a.toTransSys.Safe := by
  induction j generalizing a with
  | coi red c j ih =>
    simp only [judge] at h
    split at h
    · split at h
      · split at h <;> cases h
      · exact checkCoiAbstraction_safe ‹_› (ih h)
    · cases h
  | cex => simp only [judge] at h; split at h <;> cases h
  | safety =>
    simp only [judge] at h
    split at h
    · exact checkSafetyCert_sound ‹_›
    · cases h
  | hier =>
    simp only [judge] at h
    split at h
    · exact checkAigerHierCert_sound ‹_›
    · cases h
  | circ =>
    simp only [judge] at h
    split at h
    · exact checkAigerCircCert_sound ‹_›
    · cases h
  | compose =>
    simp only [judge] at h
    split at h
    · exact checkNComposeCert_sound ‹_›
    · cases h

theorem judge_unsafe {a : Aiger} {j : Job} (h : judge a j = .verifiedUnsafe) :
    ¬ a.toTransSys.Safe := by
  induction j generalizing a with
  | coi red c j ih =>
    simp only [judge] at h
    split at h
    · split at h
      · split at h
        · exact checkCoiProjection_cex ‹_› (ih ‹_›)
        · cases h
      · exact absurd h ‹_›
    · cases h
  | cex =>
    simp only [judge] at h
    split at h
    · exact checkAigerCex_sound ‹_›
    · cases h
  | safety | hier | circ | compose => simp only [judge] at h; split at h <;> cases h

/-- Parse the circuit, build the certificate, check it. -/
def verify (file : ByteArray) (mkJob : Aiger → Except String Job) : Verdict :=
  match parseCircuit file with
  | .error e => .rejected s!"circuit: {e}"
  | .ok a =>
    match mkJob a with
    | .error e => .rejected s!"certificate: {e}"
    | .ok j => judge a j

/-- **Main theorem.**  A `verifiedSafe` verdict means that the circuit in the file is safe, a
`verifiedUnsafe` verdict means that it is not, whatever the certificate was. -/
theorem verify_sound (file : ByteArray) (mkJob : Aiger → Except String Job) :
    (verify file mkJob = .verifiedSafe → ∃ a, Contains file a ∧ a.toTransSys.Safe) ∧
    (verify file mkJob = .verifiedUnsafe → ∃ a, Contains file a ∧ ¬ a.toTransSys.Safe) := by
  unfold verify
  split
  · exact ⟨nofun, nofun⟩
  · rename_i a ha
    split
    · exact ⟨nofun, nofun⟩
    · exact ⟨fun h => ⟨a, parseCircuit_sound ha, judge_safe h⟩,
        fun h => ⟨a, parseCircuit_sound ha, judge_unsafe h⟩⟩

/-- For binary files the verdict holds for every reading of the file, because there is only one. -/
theorem verify_sound_aig {file : ByteArray} (hb : isBinary file = true)
    (mkJob : Aiger → Except String Job) {a : Aiger} (ha : IsAig file a) :
    (verify file mkJob = .verifiedSafe → a.toTransSys.Safe) ∧
    (verify file mkJob = .verifiedUnsafe → ¬ a.toTransSys.Safe) := by
  unfold verify parseCircuit
  simp only [hb, ite_true]
  split
  · exact ⟨nofun, nofun⟩
  · rename_i b h
    rw [(parseAig_sound h).2 a ha]
    split
    · exact ⟨nofun, nofun⟩
    · exact ⟨judge_safe, judge_unsafe⟩

/-- A verdict about a failed compositional proof. -/
inductive BlameVerdict where
  /-- The top circuit has a counterexample. -/
  | verifiedCex
  /-- The module of obligation `i` in the design violates its contract; `inDesign`: and is the first to
  fail in an execution of the whole design. -/
  | verifiedBlame (i : Nat) (inDesign : Bool)
  | rejected (reason : String)
deriving Repr, DecidableEq

def judgeBlame (a : Aiger) (c : NComposeCert) (b : Blame) : BlameVerdict :=
  if checkComposeBlame a c b then
    match b with
    | .top _ => .verifiedCex
    | .node i _ _ => .verifiedBlame i false
    | .first i _ _ => .verifiedBlame i true
  else .rejected "counterexample check failed"

/-- Parse the circuit, read the bundle and the counterexample, check them. -/
def verifyBlame (file : ByteArray) (mk : Aiger → Except String (NComposeCert × Blame)) :
    BlameVerdict :=
  match parseCircuit file with
  | .error e => .rejected s!"circuit: {e}"
  | .ok a =>
    match mk a with
    | .error e => .rejected s!"certificate: {e}"
    | .ok (c, b) => judgeBlame a c b

/-- **Soundness of blame.**  All verdicts are about the circuit in the file.  `VERIFIED CEX` says that
it is unsafe.  `VERIFIED BLAME` names an obligation whose module violates its contract *in that
circuit*: `Node.ViolatedIn` does not mention the module circuit of the bundle.  `in the design` adds
that its guarantee is the first to fail in an execution of the whole circuit.  Contracts are the fields
`guarantee`, `latches` and `deps` of the manifest and its monitor. -/
theorem verifyBlame_sound (file : ByteArray) (mk : Aiger → Except String (NComposeCert × Blame)) :
    (verifyBlame file mk = .verifiedCex → ∃ a, Contains file a ∧ ¬ a.toTransSys.Safe) ∧
    ∀ i d, verifyBlame file mk = .verifiedBlame i d → ∃ a c b n, Contains file a ∧ mk a = .ok (c, b) ∧
      c.nodes[i]? = some n ∧ n.Violated ∧ n.ViolatedIn (c.host a) c ∧
      (d = true → FirstFailure (c.host a) c n) := by
  unfold verifyBlame
  split
  · exact ⟨nofun, nofun⟩
  · rename_i a ha
    split
    · exact ⟨nofun, nofun⟩
    · rename_i c b hb
      have ha := parseCircuit_sound ha
      unfold judgeBlame
      split
      · rename_i h
        have h := checkComposeBlame_holds h
        cases b with
        | top => exact ⟨fun _ => ⟨a, ha, h⟩, nofun⟩
        | node j w r =>
          refine ⟨nofun, fun i d e => ?_⟩
          cases e
          obtain ⟨n, hn, hv, hi⟩ := h
          exact ⟨a, c, _, n, ha, hb, hn, hv, hi, nofun⟩
        | first j w w' =>
          refine ⟨nofun, fun i d e => ?_⟩
          cases e
          obtain ⟨n, hn, hv, hf⟩ := h
          exact ⟨a, c, _, n, ha, hb, hn, hv, hf.violatedIn, fun _ => hf⟩
      · exact ⟨nofun, nofun⟩

/-- The same for modules that are placed on an exact reduction of the circuit.  The reduction is
checked once for all the given reasons; the verdicts are in their order. -/
def verifyBlameCoi (file : ByteArray)
    (mk : Aiger → Except String (Aiger × CoiCert × NComposeCert × List Blame)) :
    Except String (List BlameVerdict) :=
  match parseCircuit file with
  | .error e => .error s!"circuit: {e}"
  | .ok a =>
    match mk a with
    | .error e => .error s!"certificate: {e}"
    | .ok (red, coi, c, bs) =>
      if checkCoiAbstraction a red coi then
        if coneExact a (coi.target red) coi then .ok (bs.map (judgeBlame red c))
        else .error "the reduction is not exact, so counterexamples do not carry over"
      else .error "cone of influence check failed"

/-- **Soundness of blame through a reduction.**  All verdicts are about the *original* circuit in the
file: `VERIFIED CEX` says that it is unsafe, `VERIFIED BLAME` that the module violates its contract in it,
and `in the design` that its guarantee is the first to fail in one of its executions.  It is safe iff the
reduced circuit is. -/
theorem verifyBlameCoi_sound {file : ByteArray}
    {mk : Aiger → Except String (Aiger × CoiCert × NComposeCert × List Blame)} {vs : List BlameVerdict}
    (h : verifyBlameCoi file mk = .ok vs) :
    ∃ a red coi c bs, Contains file a ∧ mk a = .ok (red, coi, c, bs) ∧
      (a.toTransSys.Safe ↔ red.toTransSys.Safe) ∧
      (.verifiedCex ∈ vs → ¬ a.toTransSys.Safe) ∧
      ∀ i d, .verifiedBlame i d ∈ vs → ∃ n, c.nodes[i]? = some n ∧ n.Violated ∧
        n.ViolatedInFull a red coi (c.host red) c ∧
        (d = true → FirstFailureIn a red coi (c.host red) c n) := by
  unfold verifyBlameCoi at h
  split at h
  · cases h
  · rename_i a ha
    split at h
    · cases h
    · rename_i red coi c bs hmk
      split at h
      · split at h
        · rename_i h1 h2
          cases h
          have hc : checkCoiProjection a red coi = true := Bool.and_eq_true_iff.mpr ⟨h1, h2⟩
          refine ⟨a, red, coi, c, bs, parseCircuit_sound ha, hmk, coi_safe_iff hc, fun hv => ?_,
            fun i d hv => ?_⟩
          all_goals
            obtain ⟨b, _, hb⟩ := List.mem_map.mp hv
            unfold judgeBlame at hb
            split at hb
            case isFalse => cases hb
            have hb' := checkComposeBlame_holds ‹_›
          · cases b <;> cases hb
            exact checkCoiProjection_cex hc hb'
          · cases b with
            | top => cases hb
            | node j w r =>
              cases hb
              obtain ⟨n, hn, hv, hi⟩ := hb'
              exact ⟨n, hn, hv, hi.lift hc, nofun⟩
            | first j w w' =>
              cases hb
              obtain ⟨n, hn, hv, hf⟩ := hb'
              exact ⟨n, hn, hv, hf.violatedIn.lift hc, fun _ => hf.lift hc⟩
        · cases h
      · cases h

/-- Check that the circuit in the file `full` has the cone of influence `red`. -/
def verifyCoi (full red : ByteArray) (mkCert : Aiger → Aiger → Except String CoiCert) : Verdict :=
  match parseCircuit full, parseCircuit red with
  | .error e, _ | _, .error e => .rejected s!"circuit: {e}"
  | .ok a, .ok r =>
    match mkCert a r with
    | .error e => .rejected s!"certificate: {e}"
    | .ok c =>
      if checkCoiAbstraction a r c then .verifiedCoi (coneExact a (c.target r) c)
      else .rejected "cone of influence check failed"

/-- A `verifiedCoi` verdict means that `full` is safe if `red` is, and with `exact` also the
converse. -/
theorem verifyCoi_sound {full red : ByteArray} {mkCert : Aiger → Aiger → Except String CoiCert}
    {exact : Bool} (h : verifyCoi full red mkCert = .verifiedCoi exact) :
    ∃ a r, Contains full a ∧ Contains red r ∧ (r.toTransSys.Safe → a.toTransSys.Safe) ∧
      (exact = true → a.toTransSys.Safe → r.toTransSys.Safe) := by
  unfold verifyCoi at h
  split at h
  · cases h
  · cases h
  · rename_i a r ha hr
    split at h
    · cases h
    · split at h
      · rename_i hc
        cases h
        refine ⟨a, r, parseCircuit_sound ha, parseCircuit_sound hr, checkCoiAbstraction_safe hc,
          fun he => ?_⟩
        have hp : checkCoiProjection _ _ _ = true := Bool.and_eq_true_iff.mpr ⟨hc, he⟩
        exact (coi_safe_iff hp).mp
      · cases h

/-- Check a refutation of a CNF file. -/
def verifyCnf (file : ByteArray) (mkProof : Cnf → Except String UnsatProof) : Verdict :=
  match parseCnf file with
  | .error e => .rejected s!"formula: {e}"
  | .ok f =>
    match mkProof f with
    | .error e => .rejected s!"proof: {e}"
    | .ok p => if checkUnsat f p then .verifiedUnsat else .rejected "refutation check failed"

/-- A `verifiedUnsat` verdict means that the formula in the file is unsatisfiable. -/
theorem verifyCnf_sound {file : ByteArray} {mkProof : Cnf → Except String UnsatProof}
    (h : verifyCnf file mkProof = .verifiedUnsat) : ∃ f, ContainsCnf file f ∧ Unsat f := by
  unfold verifyCnf at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · cases h
    · split at h
      · exact ⟨f, parseCnf_sound hf, checkUnsat_sound ‹_›⟩
      · cases h

end VmcCheck
