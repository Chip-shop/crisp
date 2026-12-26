import VmcCheck.Verify
import VmcCheck.Sha256
import Lean.Data.Json

/-! Command line front end: file reading, certificate assembly and printing only.  Every verdict
comes from `VmcCheck.verify` (see `verify_sound`). -/

open VmcCheck System

def usage : String :=
"vmc-check: verified checker for AIGER model-checking certificates

  vmc-check info CIRCUIT
  vmc-check aag  CIRCUIT             print the circuit in ASCII format
  vmc-check cex  CIRCUIT WITNESS
  vmc-check ind  CIRCUIT DIR         DIR: inv init step safe
  vmc-check kind CIRCUIT DIR         DIR: [inv init step] base0 .. base<k-1> kstep
  vmc-check hier TOP DIR             DIR: [inv init step] sub map reset sim lift sub/
  vmc-check circ TOP DIR             DIR: [inv init step] m1 m2 map1 map2 reset1 reset2
                                          sim1 sim2 lift m1/ m2/
  vmc-check compose MANIFEST         proof bundle with any number of modules (BUNDLE_SPEC.md)
  vmc-check compose-cex MANIFEST ID WITNESS
                                     WITNESS shows that the module of obligation ID in the design
                                     violates its contract.  It is a run of the design in which the
                                     latches of other modules are inputs (BUNDLE_SPEC.md, Blame)
  vmc-check compose-cex MANIFEST WITNESS
                                     WITNESS is about the design; checks whether it violates the
                                     property and names the obligation that fails first.
                                     With a reduction in the bundle (field `coi`), WITNESS is about
                                     the reduced circuit and the verdict about the design
  vmc-check cnf  FORMULA.cnf PROOF   check a refutation of a DIMACS file

  vmc-check coi  CIRCUIT DIR         DIR: red coi.map -- `red` is an exact cone of influence
  vmc-check coi-ind  CIRCUIT DIR     the same, and a certificate for `red` as for `ind`,
  vmc-check coi-kind CIRCUIT DIR     `kind` or
  vmc-check coi-cex  CIRCUIT DIR     `cex` (DIR/witness); the verdict is about CIRCUIT
  vmc-check coi-reduce [--seed] CIRCUIT DIR
                                     compute red.aag and coi.map; --seed drops constraints that
                                     share nothing with the cone (safe verdicts only)

  vmc-check obligations ind|hier|circ CIRCUIT DIR
  vmc-check obligations kind CIRCUIT DIR K
                                     (strict-ind and strict-kind for the modules of `circ`)
                                     write the proof obligations as DIR/*.cnf
  vmc-check obligations compose MANIFEST
                                     write each obligation next to its proof

Circuits are AIGER 1.9 files, binary or ASCII; in DIR they are named NAME.aig or NAME.aag.
Proofs are NAME.lrat or NAME.blrat (LRAT) or NAME.drat or NAME.drup (DRAT), binary or text.
sub/, m1/ and m2/ hold an `ind` or `kind` certificate of the submodule.
Exit status: 0 verified, 1 rejected, 2 usage or I/O error."

/-- Result of assembling a certificate from files. -/
abbrev Build := ExceptT String IO

/-- The first of the files `dir/name.ext` that exists. -/
def find? (dir : FilePath) (name : String) (exts : List String) : IO (Option FilePath) :=
  (exts.map fun e => dir / s!"{name}.{e}").findM? (·.pathExists)

def readCircuit (p : FilePath) : Build Aiger := do
  match parseCircuit (← IO.FS.readBinFile p) with
  | .ok a => return a
  | .error e => throw s!"{p}: {e}"

/-- Read circuit `name` of a certificate. -/
def readPart (dir : FilePath) (name : String) : Build Aiger := do
  let some p ← find? dir name ["aig", "aag"] | throw s!"{dir / name}.aig not found"
  readCircuit p

def readInv (a : Aiger) (dir : FilePath) : Build Aiger := do
  if (← find? dir "inv" ["aig", "aag"]).isSome then readPart dir "inv" else return trueInv a

def proofFile? (dir : FilePath) (name : String) : IO (Option FilePath) :=
  find? dir name ["lrat", "blrat", "drat", "drup"]

def parseProof (p : FilePath) : IO (Except String UnsatProof) := do
  let file ← IO.FS.readBinFile p
  return if p.extension == some "lrat" || p.extension == some "blrat" then
    .ok (lratFile file) else parseDrat file

/-- Read the proof of an obligation.  A missing proof is the empty proof, which suffices when the
obligation contains the empty clause and is rejected otherwise. -/
def readProof (dir : FilePath) (name : String) : Build UnsatProof := do
  let some p ← proofFile? dir name | return .lrat []
  let r : Except String UnsatProof ← (parseProof p : IO _)
  match r with
  | .ok p => return p
  | .error e => throw s!"{p}: {e}"

def invObligations (N : Nat) (a inv : Aiger) : List (String × Cnf) :=
  [("init", initObl N a inv), ("step", stepObl N a inv)]

def indObligations (now : Nat → Bool) (a inv : Aiger) : List (String × Cnf) :=
  let N := blockSize a inv
  invObligations N a inv ++ [("safe", safeObl N a inv now)]

def kindObligations (now : Nat → Bool) (a inv : Aiger) (k : Nat) : List (String × Cnf) :=
  let N := blockSize a inv
  invObligations N a inv ++
    (List.range k).map (fun m => (s!"base{m}", baseObl N a inv now m)) ++
    [("kstep", kStepObl N a inv now k)]

/-- Read the proofs of a safety certificate: `k`-induction if `k > 0`, otherwise the invariant alone
implies the property. -/
def readSafetyProofs (inv : Aiger) (k : Nat) (dir : FilePath) : Build SafetyCert := do
  let init ← readProof dir "init"
  let step ← readProof dir "step"
  if k = 0 then return .ind inv init step (← readProof dir "safe")
  let bases ← (List.range k).mapM fun m => readProof dir s!"base{m}"
  return .kind inv init step bases (← readProof dir "kstep")

def readSafety (a : Aiger) (dir : FilePath) : Build SafetyCert := do
  let mut k := 0
  while (← proofFile? dir s!"base{k}").isSome do k := k + 1
  readSafetyProofs (← readInv a dir) k dir

def readMap (p : FilePath) : Build PortMap := do
  match parseMap (← IO.FS.readFile p) with
  | .ok m => return m
  | .error e => throw s!"{p}: {e}"

def hierObligations (top inv sub : Aiger) (m : PortMap) : List (String × Cnf) :=
  let N := viewSize top inv sub emptyAiger
  invObligations N top inv ++ [("reset", resetObl N top sub m),
    ("sim", simObl N top inv sub emptyAiger m emptyMap),
    ("lift", liftObl N top inv sub emptyAiger m emptyMap)]

def circObligations (top inv m₁ m₂ : Aiger) (p₁ p₂ : PortMap) : List (String × Cnf) :=
  let N := viewSize top inv m₁ m₂
  invObligations N top inv ++ [("reset1", resetObl N top m₁ p₁), ("reset2", resetObl N top m₂ p₂),
    ("sim1", simObl N top inv m₁ m₂ p₁ p₂), ("sim2", simObl N top inv m₂ m₁ p₂ p₁),
    ("lift", liftObl N top inv m₁ m₂ p₁ p₂)]

def proofsOf (dir : FilePath) (names : List String) : Build (String → UnsatProof) := do
  let ps ← names.mapM fun n => return (n, ← readProof dir n)
  return fun n => (ps.lookup n).getD (.lrat [])

def readHier (top : Aiger) (dir : FilePath) : Build HierCert := do
  let inv ← readInv top dir
  let sub ← readPart dir "sub"
  let map ← readMap (dir / "map")
  let p ← proofsOf dir ["init", "step", "reset", "sim", "lift"]
  return { inv, sub, map, pfInit := p "init", pfStep := p "step", pfReset := p "reset",
           pfSim := p "sim", pfLift := p "lift",
           subCert := ← readSafety sub (dir / "sub") }

def readCirc (top : Aiger) (dir : FilePath) : Build CircCert := do
  let inv ← readInv top dir
  let m₁ ← readPart dir "m1"
  let m₂ ← readPart dir "m2"
  let map₁ ← readMap (dir / "map1")
  let map₂ ← readMap (dir / "map2")
  let p ← proofsOf dir ["init", "step", "reset1", "reset2", "sim1", "sim2", "lift"]
  return { inv, m₁, m₂, map₁, map₂, pfInit := p "init", pfStep := p "step",
           pfReset₁ := p "reset1", pfReset₂ := p "reset2", pfSim₁ := p "sim1",
           pfSim₂ := p "sim2", pfLift := p "lift",
           cert₁ := ← readSafety m₁ (dir / "m1"),
           cert₂ := ← readSafety m₂ (dir / "m2") }

/-! Cones of influence.  `red` is the reduced circuit and `coi.map` says where its parts come from. -/

def readCoiMap (full red : Aiger) (p : FilePath) : Build CoiCert := do
  unless ← p.pathExists do throw s!"{p} not found"
  match parseCoi full red (← IO.FS.readFile p) with
  | .ok c => return c
  | .error e => throw s!"{p}: {e}"

/-- A certificate for the reduced circuit in `dir`, as one for `full`. -/
def readCoi (full : Aiger) (dir : FilePath) (inner : Aiger → Build Job) : Build Job := do
  let red ← readPart dir "red"
  return .coi red (← readCoiMap full red (dir / "coi.map")) (← inner red)

def readWitness (p : FilePath) : Build Witness := do
  match parseWitness (← IO.FS.readFile p) with
  | .ok w => return w
  | .error e => throw s!"witness: {e}"

/-! Proof bundles, see BUNDLE_SPEC.md. -/

open Lean (Json FromJson fromJson?)

/-- An optional field. -/
def field? (α : Type) [FromJson α] (j : Json) (key : String) : Except String (Option α) :=
  match j.getObjVal? key with
  | .error _ => return none
  | .ok v => (some <$> fromJson? v).mapError (s!"field '{key}': " ++ ·)

def field (α : Type) [FromJson α] (j : Json) (key : String) : Except String α := do
  let some v ← field? α j key | throw s!"missing field '{key}'"
  return v

/-- Reject misspelled fields. -/
def onlyFields (j : Json) (keys : List String) : Except String Unit := do
  for (k, _) in (← j.getObj?).toList do
    unless keys.contains k do throw s!"unknown field '{k}'"

/-- A file of the bundle.  Names are relative and stay inside the bundle. -/
def bundlePath (dir : FilePath) (name : String) : Except String FilePath := do
  let p : FilePath := name
  if p.isAbsolute || p.components.contains ".." then throw s!"path '{name}' leaves the bundle"
  return dir / p

def bundleCircuit (dir : FilePath) (name : String) : Build Aiger := do
  let p ← bundlePath dir name
  unless ← p.pathExists do throw s!"{p} not found"
  readCircuit p

/-- A node with its place in the bundle. -/
structure NodeFiles where
  dir : FilePath
  k : Nat
  inv : Aiger

/-- A certificate without proofs, and where the proofs are. -/
structure Bundle where
  dir : FilePath
  cert : NComposeCert
  files : List NodeFiles

/-- Compare the listed files with their hashes. -/
def checkHashes (dir : FilePath) (m : Json) : Build Unit := do
  let some (.obj hashes) ← field? Json m "sha256" | return
  for (name, h) in hashes.toList do
    let p ← bundlePath dir name
    unless ← p.pathExists do throw s!"{p} not found"
    unless h.getStr?.toOption == some (Sha256.hash (← IO.FS.readBinFile p)) do
      throw s!"SHA-256 of '{name}' does not match"

def readNode (dir : FilePath) (host : Aiger) (index : Std.HashMap String Nat)
    (latchIndex : Std.HashMap Nat Nat) (j : Json) : Build (Node × NodeFiles) := do
  onlyFields j ["id", "hop", "circuit", "witness", "proofs", "latches", "inputs", "deps", "now",
    "guarantee"]
  let sub ← bundleCircuit dir (← field String j "circuit")
  let latch ← (← field (Array Nat) j "latches").mapM fun l =>
    -- constants are encoded as an index beyond all latches
    if l < 2 then pure (2 ^ 62, l == 1) else match latchIndex[l / 2]? with
      | some i => pure (i, l % 2 == 1)
      | none => throw s!"literal {l} is not a latch"
  let deps ← (← field (List Json) j "deps").mapM fun d => do
    onlyFields d ["id", "kind"]
    let id ← field String d "id"
    let some i := index[id]? | throw s!"unknown obligation '{id}'"
    match ← field String d "kind" with
    | "strict_past" => return (i, DepKind.strictPast)
    | "same_cycle" => return (i, DepKind.sameCycle)
    | k => throw s!"unknown dependency kind '{k}'"
  let now ← ((← field? (List Nat) j "now").getD []).mapM fun i =>
    match sub.constraints[i]? with
    | some l => pure l
    | none => throw s!"'now' refers to constraint {i} of {sub.constraints.size}"
  let (inv, k) ← match j.getObjVal? "witness" with
    | .ok (.str w) => pure (← bundleCircuit dir w, 0)
    | .ok w => do
      onlyFields w ["k", "invariant"]
      let inv ← match ← field? String w "invariant" with
        | some i => bundleCircuit dir i
        | none => pure (trueInv sub)
      pure (inv, ← field Nat w "k")
    | .error _ => pure (trueInv sub, 0)
  let n : Node := { (default : Node) with
    id := ← field String j "id", hop := ← field Nat j "hop", sub, deps, now
    guarantee := (← field? (List Nat) j "guarantee").getD []
    map := ⟨latch, ← field (Array Nat) j "inputs"⟩ }
  for l in n.map.input do unless l / 2 ≤ host.maxVar do throw s!"literal {l} does not exist"
  return (n, { dir := ← bundlePath dir (← field String j "proofs"), k, inv })

/-- Everything in the manifest except the proofs. -/
def readBundle (dir : FilePath) (m : Json) (top : Aiger) : Build Bundle := do
  onlyFields m ["format", "top", "coi", "monitor", "invariant", "proofs", "obligations", "lift", "sha256"]
  checkHashes dir m
  let monitor : Monitor ← match ← field? Json m "monitor" with
    | some j => do
      onlyFields j ["circuit", "inputs"]
      pure ⟨← bundleCircuit dir (← field String j "circuit"), ← field (Array Nat) j "inputs"⟩
    | none => pure ⟨emptyAiger, #[]⟩
  unless monitor.input.size == monitor.circuit.numInputs do throw "monitor: wrong number of inputs"
  let host := extend top monitor
  let inv ← match ← field? String m "invariant" with
    | some i => bundleCircuit dir i
    | none => pure (trueInv host)
  let obls ← field (List Json) m "obligations"
  let mut index : Std.HashMap String Nat := {}
  for j in obls do
    let id ← field String j "id"
    if index.contains id then throw s!"two obligations are called '{id}'"
    index := index.insert id index.size
  let latchIndex := (List.range host.numLatches).foldl (init := {}) fun t j =>
    t.insert (host.latchVar j) j
  let nodes ← obls.mapM fun j => do
    let id ← field String j "id"
    tryCatch (readNode dir host index latchIndex j) fun e => throw s!"obligation '{id}': {e}"
  let lift ← match ← field? (List String) m "lift" with
    | none => pure (List.range nodes.length)
    | some ids => ids.mapM fun id => match index[id]? with
      | some i => pure i
      | none => throw s!"unknown obligation '{id}'"
  return { dir := ← bundlePath dir ((← field? String m "proofs").getD "."),
           cert := { (default : NComposeCert) with monitor, inv, nodes := nodes.map (·.1), lift },
           files := nodes.map (·.2) }

/-- The reduced circuit of the field `coi`, on which the modules are placed instead of `top`. -/
def bundleCoi (dir : FilePath) (m : Json) (top : Aiger) : Build (Option (Aiger × CoiCert)) := do
  let some j ← field? Json m "coi" | return none
  onlyFields j ["circuit", "map"]
  let red ← bundleCircuit dir (← field String j "circuit")
  return some (red, ← readCoiMap top red (← bundlePath dir (← field String j "map")))

/-- The obligations of the whole proof. -/
def globalObligations (top : Aiger) (c : NComposeCert) : List (String × Cnf) :=
  let N := c.size top
  invObligations N (c.host top) c.inv ++
    [("lift", nodesLiftObl N (c.host top) c.inv (c.pick c.lift))]

/-- The obligations that place a node in the top circuit. -/
def nodeObligations (N : Nat) (host : Aiger) (c : NComposeCert) (n : Node) : List (String × Cnf) :=
  [("reset", resetObl N host n.sub n.map), ("sim", nodeSimObl N host c.inv (c.deps n) n),
    ("now", nodeNowObl N host c.inv (c.same n) n)]

def localObligations (n : Node) (f : NodeFiles) : List (String × Cnf) :=
  if f.k = 0 then indObligations n.now.contains n.sub f.inv
  else kindObligations n.now.contains n.sub f.inv f.k

def readNodeProofs (n : Node) (f : NodeFiles) : Build Node := do
  let p ← proofsOf f.dir ["reset", "sim", "now"]
  return { n with pfReset := p "reset", pfSim := p "sim", pfNow := p "now",
                  cert := ← readSafetyProofs f.inv f.k f.dir }

def Bundle.readProofs (b : Bundle) : Build NComposeCert := do
  let c := b.cert
  let g ← proofsOf b.dir ["init", "step", "lift"]
  let tasks ← (c.nodes.zip b.files).mapM fun (n, f) =>
    IO.asTask (readNodeProofs n f).run
  let nodes ← tasks.mapM fun t => ExceptT.mk (IO.ofExcept t.get)
  return { c with nodes, pfInit := g "init", pfStep := g "step", pfLift := g "lift" }

/-- The certificate in a manifest. -/
def readCompose (dir : FilePath) (m : Json) (top : Aiger) : Build Job := do
  match ← bundleCoi dir m top with
  | none => return .compose (← (← readBundle dir m top).readProofs)
  | some (red, c) => return .coi red c (.compose (← (← readBundle dir m red).readProofs))

/-- Read the manifest and pass on the path of the top circuit and the rest. -/
def withManifest (path : FilePath) (f : FilePath → FilePath → Json → IO UInt32) : IO UInt32 := do
  let dir := path.parent.getD "."
  let read : Build (FilePath × Json) := do
    let some text := String.fromUTF8? (← IO.FS.readBinFile path) | throw "not UTF-8"
    let m ← Json.parse text
    unless (← field String m "format") == "vmc-bundle-v1" do throw "unknown format"
    return (← bundlePath dir (← field String m "top"), m)
  match ← read.run with
  | .error e => IO.println s!"REJECTED: manifest: {e}"; return 1
  | .ok (top, m) => f dir top m

/-! Diagnostics.  These run only after `verify` has rejected and cannot change the verdict. -/

def failing (obls : List (String × Cnf)) (proofs : List UnsatProof) : List String :=
  (obls.zip proofs).filterMap fun ((n, f), p) => if checkUnsat f p then none else some n

def structural (a inv : Aiger) : List String :=
  (if a.wf then [] else ["circuit not well-formed"]) ++
  (if a.badLits.isEmpty then ["circuit has no safety property"] else []) ++
  (if invOk a inv then [] else ["invariant circuit does not fit"])

def diagnoseSafety (now : Nat → Bool) (a : Aiger) : SafetyCert → List String
  | .ind inv i s p => match structural a inv with
    | [] => failing (indObligations now a inv) [i, s, p]
    | e => e
  | .kind inv i s bs p => match structural a inv with
    | [] => failing (kindObligations now a inv bs.length) (i :: s :: bs ++ [p])
    | e => e

/-- The parts of a reduction that do not fit. -/
def diagnoseCoi (a red : Aiger) (c : CoiCert) : List String :=
  if !a.wf then ["circuit not well-formed"] else if !red.wf then ["reduced circuit not well-formed"] else
  if !mergeOk red c then ["copies of gates in the reduced circuit differ"] else
  let red := c.target red
  let latch := fun k =>
    c.look (a.latchVar (c.latchAt k)) == 2 * red.latchVar k + 1 &&
    a.latchInit (c.latchAt k) == red.latchInit k && c.map (a.latchNext (c.latchAt k)) == red.latchNext k + 1
  match (List.range red.numLatches).find? (!latch ·) with
  | some k => [s!"latch {k} of the cone differs from latch {c.latchAt k}"]
  | none =>
    if !coneOk a red c (Aiger.invert a.numLatches c.latch) (Aiger.invert a.numInputs c.input) red.gateIndex
      then ["the cones differ"] else
    (if allKept c 0 a.badLits red.badLits then [] else ["a bad literal is missing"]) ++
    (if noneAdded c 1 a.constraints.toList red.constraints.toList then [] else ["a constraint was added"])

def diagnose (a : Aiger) : Job → List String
  | .coi red c j => match diagnoseCoi a red c, j with
    | [], .cex _ => if checkCoiProjection a red c then (diagnose red j).map ("cone: " ++ ·) else []
    | [], _ => (diagnose red j).map ("cone: " ++ ·)
    | e, _ => e
  | .safety c => diagnoseSafety (Aiger.sel false) a c
  | .cex w =>
    if !a.wf then ["circuit not well-formed"]
    else if w.init.size != a.numLatches || !a.initOk w.init then ["initial state"]
    else
      -- the shortest prefix that does not replay as a legal execution
      let gates := a.orderedGates a.topoOrder
      let legal := { a with bads := #[1] }
      match (List.range w.inputs.length).find? fun k =>
          !legal.replay (Aiger.sel false) gates [] w.init (w.inputs.take (k + 1)) with
      | some k => [s!"step {k} is not legal"]
      | none => ["the claimed bad state is not reached"]
  | .hier c => match structural a c.inv with
    | [] =>
      if !viewOkB a c.inv c.sub emptyAiger c.map emptyMap then ["submodule or port map"] else
      failing (hierObligations a c.inv c.sub c.map)
        [c.pfInit, c.pfStep, c.pfReset, c.pfSim, c.pfLift] ++
      (diagnoseSafety (Aiger.sel false) c.sub c.subCert).map ("sub/" ++ ·)
    | e => e
  | .circ c => match structural a c.inv with
    | [] =>
      if !viewOkB a c.inv c.m₁ c.m₂ c.map₁ c.map₂ then ["submodule or port map"] else
      failing (circObligations a c.inv c.m₁ c.m₂ c.map₁ c.map₂)
        [c.pfInit, c.pfStep, c.pfReset₁, c.pfReset₂, c.pfSim₁, c.pfSim₂, c.pfLift] ++
      (diagnoseSafety (Aiger.sel true) c.m₁ c.cert₁).map ("m1/" ++ ·) ++
      (diagnoseSafety (Aiger.sel true) c.m₂ c.cert₂).map ("m2/" ++ ·)
    | e => e
  | .compose c =>
    let N := c.size a
    let host := c.host a
    match structural host c.inv with
    | [] =>
      let ports := c.nodes.filter fun n => !(n.sub.wf && n.map.ok host n.sub)
      let hops := c.nodes.flatMap fun n => ((c.same n).filter fun d => !decide (n.hop < d.hop)).map
        fun d => s!"{n.id}: same-cycle use of {d.id} needs a larger hop, {n.hop} -> {d.hop}"
      if !ports.isEmpty then ports.map fun n => s!"{n.id}: circuit or port map"
      else if !hops.isEmpty then hops else
      failing (globalObligations a c) [c.pfInit, c.pfStep, c.pfLift] ++ c.nodes.flatMap fun n =>
        (failing (nodeObligations N host c n) [n.pfReset, n.pfSim, n.pfNow] ++
          diagnoseSafety n.now.contains n.sub n.cert).map (s!"{n.id}/" ++ ·)
    | e => e

/-- The reason why a run with an open environment does not blame `n`. -/
def diagnoseOpen (host : Aiger) (c : NComposeCert) (n : Node) : Blame → String
  | .node _ w fs => Id.run do
    if !host.wf then return "circuit not well-formed"
    let gates := host.orderedGates host.topoOrder
    let own := n.map.latch.toList.map (·.1) |>.filter (· < host.numLatches)
    let name := fun j => s!"latch {j}"
    let mut next : Option (Array Bool) := none
    for ((st, i), t) in fs.zipIdx do
      let last := t + 1 == fs.length
      let wrong := own.find? fun j => match next with
        | some s => st.getD j false != s.getD j false
        | none => host.latchInit j == some (!st.getD j false)
      if let some j := wrong then
        return if t == 0 then s!"{name j} does not start in reset" else s!"step {t}: {name j} does not follow the design"
      let v := host.simulate gates st i
      if !host.frameOk (Aiger.sel false) st i v then return s!"step {t} breaks a constraint of the design"
      if let some d := (if last then c.same n else c.deps n).find? (!·.keepsB v) then
        return s!"step {t} breaks the guarantee of {d.id}, which {n.id} may assume"
      if last && n.keepsB v then return s!"the guarantee of {n.id} holds in the last step"
      next := some (host.nextArr v)
    if fs.isEmpty then return "no steps"
    if !declaredB host c.nodes then return "a guarantee is not about nets of the design"
    if !checkAigerCexIf n.now.contains n.sub w then return s!"the circuit of {n.id} in the bundle does not fail in this run"
    return ""
  | _ => ""

/-- Verify `circuit` with the certificate assembled by `build`, print the verdict. -/
def run (circuit : FilePath) (build : Aiger → Build Job) : IO UInt32 := do
  let file ← IO.FS.readBinFile circuit
  -- The builder needs the circuit to delimit proofs; `verify` parses the same file again.
  let job : Except String Job ← match parseCircuit file with
    | .ok a => (build a).run
    | .error e => pure (.error e)
  match verify file (fun _ => job) with
  | .verifiedSafe => IO.println "VERIFIED SAFE"; return 0
  | .verifiedUnsafe => IO.println "VERIFIED UNSAFE"; return 0
  | .verifiedUnsat | .verifiedCoi _ => return 2 -- not a verdict about circuits
  | .rejected r =>
    let why := match parseCircuit file, job with
      | .ok a, .ok j => match diagnose a j with
        | [] => ""
        | e => s!" ({", ".intercalate e})"
      | _, _ => ""
    IO.println s!"REJECTED: {r}{why}"
    return 1

/-- Verify a refutation of a CNF file, print the verdict. -/
def runCnf (formula proof : FilePath) : IO UInt32 := do
  let p ← parseProof proof
  match verifyCnf (← IO.FS.readBinFile formula) (fun _ => p) with
  | .verifiedUnsat => IO.println "VERIFIED UNSAT"; return 0
  | .rejected r => IO.println s!"REJECTED: {r}"; return 1
  | _ => return 2 -- not a verdict about formulas

/-- Verify that `dir/red` is a cone of influence of `circuit`. -/
def runCoi (circuit dir : FilePath) : IO UInt32 := do
  let some red ← find? dir "red" ["aig", "aag"] | IO.eprintln s!"{dir / "red"}.aig not found"; return 2
  let full ← IO.FS.readBinFile circuit
  let small ← IO.FS.readBinFile red
  let map ← IO.FS.readFile (dir / "coi.map")
  match verifyCoi full small fun a r => parseCoi a r map with
  | .verifiedCoi true => IO.println "VERIFIED COI"; return 0
  | .verifiedCoi false => IO.println "VERIFIED COI (safety only)"; return 0
  | .rejected r =>
    let why := match parseCircuit full, parseCircuit small with
      | .ok a, .ok s => match parseCoi a s map with
        | .ok c => s!" ({", ".intercalate (diagnoseCoi a s c)})"
        | .error _ => ""
      | _, _ => ""
    IO.println s!"REJECTED: {r}{why}"
    return 1
  | _ => return 2 -- not a verdict about reductions

def coiReduce (seed : Bool) (circuit dir : FilePath) : IO UInt32 := do
  match ← (readCircuit circuit).run with
  | .error e => IO.eprintln e; return 2
  | .ok a =>
    let (red, c) := a.reduce seed
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir / "red.aag") (aagText red)
    IO.FS.writeFile (dir / "coi.map") (coiText c)
    IO.println s!"latches {a.numLatches} -> {red.numLatches}, inputs {a.numInputs} -> {red.numInputs}, gates {a.ands.size} -> {red.ands.size}, constraints {a.constraints.size} -> {red.constraints.size}"
    return 0

def writeObligations (dir : FilePath) (obls : List (String × Cnf)) : IO Unit := do
  IO.FS.createDirAll dir
  for (n, f) in obls do
    IO.FS.writeFile (dir / s!"{n}.cnf") (dimacs f)
    IO.println s!"{dir / n}.cnf: {f.length} clauses"

def obligations (circuit dir : FilePath) (f : Aiger → Build (List (String × Cnf))) :
    IO UInt32 := do
  match ← (do f (← readCircuit circuit) : Build _).run with
  | .ok obls => writeObligations dir obls; return 0
  | .error e => IO.eprintln e; return 2

/-- Check why a bundle fails.  With the field `coi`, the witness is about the reduced circuit; the
reduction is checked as well and the verdict is about the design. -/
def composeCex (dir top : FilePath) (m : Json) (id : Option String) (witness : FilePath) :
    IO UInt32 := do
  let file ← IO.FS.readBinFile top
  let read : Build (Aiger × Option (Aiger × CoiCert) × NComposeCert × Witness) := do
    let a ← readCircuit top
    let coi ← bundleCoi dir m a
    let on := match coi with | some (red, _) => red | none => a
    return (a, coi, (← readBundle dir m on).cert, ← readWitness witness)
  let reject := fun (r : String) => do IO.println s!"REJECTED: {r}"; return 1
  match ← read.run with
  | .error e => reject s!"certificate: {e}"
  | .ok (a, coi, c, w) =>
    let name := fun i => (c.nodes.getD i default).id
    let on := match coi with | some (red, _) => red | none => a
    let undeclared := (c.nodes.find? (·.guarantee.isEmpty)).map fun n => s!"obligation '{n.id}' declares no guarantee"
    let verdicts : List Blame → Except String (List BlameVerdict) := fun bs => match coi with
      | none => return bs.map fun b => verifyBlame file fun _ => return (c, b)
      | some (red, cert) => verifyBlameCoi file fun _ => return (red, cert, c, bs)
    let coiFailure := fun (r : String) => match coi with
      | some (red, cert) => match diagnoseCoi a red cert with
        | [] => r
        | e => s!"{r} ({", ".intercalate e})"
      | none => r
    match id with
    | some id =>
      match c.nodes.findIdx? (·.id == id) with
      | none => reject s!"certificate: unknown obligation '{id}'"
      | some i => if let some r := undeclared then reject s!"certificate: {r}" else
        match openBlame on c i w with
        | .error r => reject s!"certificate: {r}"
        | .ok b => match verdicts [b] with
          | .error r => reject (coiFailure r)
          | .ok [.verifiedBlame i _] => IO.println s!"VERIFIED BLAME {name i}"; return 0
          | .ok [.rejected r] => reject s!"{r} ({diagnoseOpen (c.host on) c (c.nodes.getD i default) b})"
          | .ok _ => return 2 -- not a verdict about modules
    | none =>
      let blames := if undeclared.isSome then [] else findBlame on c w
      match verdicts (.top w :: blames) with
      | .error r => reject (coiFailure r)
      | .ok vs =>
        let cex := vs.contains .verifiedCex
        if cex then IO.println "VERIFIED CEX"
        let found := vs.findSome? fun
          | .verifiedBlame i _ => some (name i)
          | _ => none
        match found with
        | some n => IO.println s!"VERIFIED BLAME {n} in the design"; return 0
        | none =>
          let why := if let some r := undeclared then r else if blames.isEmpty then "every obligation keeps its guarantee in this execution"
            else "no module that fails first violates its contract in this execution"
          if cex then IO.println s!"no blame: {why}"; return 0
          reject s!"not a counterexample, and {why}"

def composeObligations (dir circuit : FilePath) (m : Json) : IO UInt32 := do
  let read : Build (Aiger × Bundle) := do
    let top ← readCircuit circuit
    let a := match ← bundleCoi dir m top with
      | some (red, _) => red
      | none => top
    return (a, ← readBundle dir m a)
  match ← read.run with
  | .error e => IO.eprintln e; return 2
  | .ok (a, b) =>
    let N := b.cert.size a
    let host := b.cert.host a
    writeObligations b.dir (globalObligations a b.cert)
    for (n, f) in b.cert.nodes.zip b.files do
      writeObligations f.dir (nodeObligations N host b.cert n ++ localObligations n f)
    return 0

def info (circuit : FilePath) : IO UInt32 := do
  match parseCircuit (← IO.FS.readBinFile circuit) with
  | .error e => IO.println s!"REJECTED: circuit: {e}"; return 1
  | .ok a =>
    IO.println s!"inputs {a.numInputs}, latches {a.numLatches}, gates {a.ands.size}, bad {a.badLits.length}, constraints {a.constraints.size}, well-formed {a.wf}"
    unless a.justice.isEmpty && a.fairness.isEmpty do
      IO.println "note: justice and fairness sections are not part of the safety property"
    return 0

def dispatch : List String → IO UInt32
  | ["info", c] => info c
  | ["aag", c] => do
      match parseCircuit (← IO.FS.readBinFile c) with
      | .ok a => IO.print (aagText a); return 0
      | .error e => IO.println s!"REJECTED: circuit: {e}"; return 1
  | ["cnf", f, p] => runCnf f p
  | ["cex", c, w] => run c fun _ => return .cex (← readWitness w)
  | ["ind", c, d] => run c fun a => return .safety (← readSafety a d)
  | ["kind", c, d] => run c fun a => return .safety (← readSafety a d)
  | ["coi", c, d] => runCoi c d
  | ["coi-ind", c, d] | ["coi-kind", c, d] => run c fun a =>
      readCoi a d fun red => return .safety (← readSafety red d)
  | ["coi-cex", c, d] => run c fun a =>
      readCoi a d fun _ => return .cex (← readWitness (FilePath.mk d / "witness"))
  | ["coi-reduce", c, d] => coiReduce false c d
  | ["coi-reduce", "--seed", c, d] => coiReduce true c d
  | ["hier", c, d] => run c fun a => return .hier (← readHier a d)
  | ["circ", c, d] => run c fun a => return .circ (← readCirc a d)
  | ["compose", m] => withManifest m fun dir top m => run top (readCompose dir m)
  | ["compose-cex", m, w] => withManifest m fun dir top m => composeCex dir top m none w
  | ["compose-cex", m, id, w] => withManifest m fun dir top m => composeCex dir top m (some id) w
  | ["obligations", "compose", m] => withManifest m composeObligations
  | ["obligations", "ind", c, d] =>
      obligations c d fun a => return indObligations (Aiger.sel false) a (← readInv a d)
  | ["obligations", "kind", c, d, k] => do
      let some k := k.toNat? | IO.eprintln usage; return 2
      obligations c d fun a => return kindObligations (Aiger.sel false) a (← readInv a d) k
  | ["obligations", "strict-ind", c, d] =>
      obligations c d fun a => return indObligations (Aiger.sel true) a (← readInv a d)
  | ["obligations", "strict-kind", c, d, k] => do
      let some k := k.toNat? | IO.eprintln usage; return 2
      obligations c d fun a => return kindObligations (Aiger.sel true) a (← readInv a d) k
  | ["obligations", "hier", c, d] => obligations c d fun a => do
      let d : FilePath := d
      return hierObligations a (← readInv a d) (← readPart d "sub") (← readMap (d / "map"))
  | ["obligations", "circ", c, d] => obligations c d fun a => do
      let d : FilePath := d
      return circObligations a (← readInv a d) (← readPart d "m1")
        (← readPart d "m2") (← readMap (d / "map1")) (← readMap (d / "map2"))
  | _ => do IO.eprintln usage; return 2

def main (args : List String) : IO UInt32 := do
  try dispatch args
  catch e => IO.eprintln s!"error: {e}"; return 2
