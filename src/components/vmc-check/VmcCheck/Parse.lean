import VmcCheck.Cex
import VmcCheck.Compose
import VmcCheck.CoiReduce
import VmcCheck.Binary

/-!
# File formats

* `parseAag`: ASCII AIGER 1.9.  The result is re-rendered and compared with the token lines of
  the file, so `parseAag_encodes` states what the parsed circuit has to do with the file.
* `parseCircuit`: ASCII or binary AIGER (`VmcCheck.Binary`), told apart by the first bytes.
* `parseDimacs`: CNF files, for checking a refutation without a circuit.
* AIGER witnesses, DRAT proofs and port maps.  These are untrusted: certificates are checked after
  parsing.  LRAT proofs are not parsed at all, see `VmcCheck.Stream`.
-/

namespace VmcCheck

/-- Decimal digits only (no sign, separator or blank). -/
def natTok (s : String) : Except String Nat :=
  if !s.isEmpty && s.all Char.isDigit then
    .ok (s.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
  else .error s!"expected a number, found '{s}'"

def natLine (s : String) : Except String (List Nat) := (s.splitOn " ").mapM natTok

namespace Aiger

/-- The body lines of a circuit in file order, with latch reset values written out. -/
def render (a : Aiger) : List (List Nat) :=
  a.inputs.toList.map (fun v => [2 * v]) ++
  a.latches.toList.map (fun l => [2 * l.var, l.next,
    match l.init with
    | some false => 0
    | some true => 1
    | none => 2 * l.var]) ++
  a.outputs.toList.map (fun l => [l]) ++
  a.bads.toList.map (fun l => [l]) ++
  a.constraints.toList.map (fun l => [l]) ++
  a.justice.toList.map (fun j => [j.size]) ++
  a.justice.toList.flatMap (fun j => j.toList.map fun l => [l]) ++
  a.fairness.toList.map (fun l => [l]) ++
  a.ands.toList.map (fun g => [2 * g.var, g.rhs0, g.rhs1])

end Aiger

/-- Write out the default reset value `0` in the `L` latch lines that follow the `I` input
lines. -/
def padLatches (I L : Nat) (body : List (List Nat)) : List (List Nat) :=
  body.take I ++ ((body.drop I).take L).map (fun l => if l.length = 2 then l ++ [0] else l) ++
    body.drop (I + L)

/-- Circuit `a` is what the header `hd` and the body lines `body` say, literally. -/
def Encodes (a : Aiger) (hd : List Nat) (body : List (List Nat)) : Prop :=
  a.header = hd ++ List.replicate (9 - hd.length) 0 ∧
    a.render = padLatches a.numInputs a.numLatches body

instance (a : Aiger) (hd : List Nat) (body : List (List Nat)) : Decidable (Encodes a hd body) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Split an `.aag` file into header numbers and body lines; checks that whatever follows the
body is a symbol table and an optional comment section. -/
def aagLines (text : String) : Except String (List Nat × List (List Nat)) := do
  match text.splitOn "\n" with
  | [] => throw "empty file"
  | h :: rest =>
    let toks := h.splitOn " "
    unless toks.head? == some "aag" do throw "not an ASCII AIGER file ('aag' header missing)"
    let hd ← toks.tail.mapM natTok
    unless 5 ≤ hd.length && hd.length ≤ 9 do throw "bad AIGER header"
    let get := fun i => hd.getD i 0
    let fixed := get 1 + get 2 + get 3 + get 5 + get 6
    let isNum := fun (s : String) => (s.front).isDigit
    let numeric := rest.takeWhile isNum
    let after := (rest.drop numeric.length).takeWhile (· != "c")
    unless after.all (fun s => s.isEmpty || "ilobcjf".contains s.front) do
      throw "unexpected text after the circuit"
    let body ← numeric.mapM natLine
    -- `J` justice sizes, then that many literals
    let justice := ((body.drop fixed).take (get 7)).foldl (fun n l => n + 1 + l.headD 0) 0
    unless body.length == fixed + justice + get 8 + get 4 do
      throw s!"expected {fixed + justice + get 8 + get 4} body lines, found {body.length}"
    return (hd, body)

/-- Untrusted: read a circuit off the token lines. -/
def decodeAag (hd : List Nat) (body : List (List Nat)) : Aiger := Id.run do
  let get := fun i => hd.getD i 0
  let take1 := fun (n : Nat) (b : List (List Nat)) =>
    (((b.take n).map (·.headD 0)).toArray, b.drop n)
  let (inputs, b) := take1 (get 1) body
  let latches := ((b.take (get 2)).map fun l =>
    let lit := l.headD 0
    let reset := l.getD 2 0
    ({ var := lit / 2, next := l.getD 1 0,
       init := if reset == 0 then some false else if reset == 1 then some true else none } :
      Latch)).toArray
  let b := b.drop (get 2)
  let (outputs, b) := take1 (get 3) b
  let (bads, b) := take1 (get 5) b
  let (constraints, b) := take1 (get 6) b
  let (sizes, b) := take1 (get 7) b
  let mut rest := b
  let mut justice : Array (Array Nat) := #[]
  for n in sizes do
    let (j, rest') := take1 n rest
    justice := justice.push j
    rest := rest'
  let (fairness, gates) := take1 (get 8) rest
  let ands := (gates.map fun l =>
    ({ var := l.headD 0 / 2, rhs0 := l.getD 1 0, rhs1 := l.getD 2 0 } : AndGate)).toArray
  return { maxVar := get 0, inputs := inputs.map (· / 2), latches, outputs, ands, bads,
           constraints, justice, fairness }

/-- Parse an ASCII AIGER file. -/
def parseAag (text : String) : Except String Aiger := do
  let (hd, body) ← aagLines text
  let a := decodeAag hd body
  if Encodes a hd body then return a
  else throw "malformed AIGER body"

/-- **Parser soundness**: a parsed circuit renders back to exactly the numbers in the file. -/
theorem parseAag_encodes {text : String} {a : Aiger} (h : parseAag text = .ok a) :
    ∃ hd body, aagLines text = .ok (hd, body) ∧ Encodes a hd body := by
  unfold parseAag at h
  cases hl : aagLines text with
  | error e => rw [hl] at h; cases h
  | ok r =>
    obtain ⟨hd, body⟩ := r
    rw [hl] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i he; cases h; exact ⟨hd, body, rfl, he⟩
    · cases h

/-- The file starts like a binary AIGER file. -/
def isBinary (file : ByteArray) : Bool := file.extract 0 4 == "aig ".toUTF8

/-- Parse an AIGER file in either format. -/
def parseCircuit (file : ByteArray) : Except String Aiger :=
  if isBinary file then parseAig file
  else match String.fromUTF8? file with
    | some text => parseAag text
    | none => .error "not an AIGER file"

/-- `file` is an AIGER file, ASCII or binary, that contains circuit `a`. -/
def Contains (file : ByteArray) (a : Aiger) : Prop :=
  IsAig file a ∨ ∃ text hd body, String.fromUTF8? file = some text ∧
    aagLines text = .ok (hd, body) ∧ Encodes a hd body

theorem parseCircuit_sound {file : ByteArray} {a : Aiger} (h : parseCircuit file = .ok a) :
    Contains file a := by
  unfold parseCircuit at h
  split at h
  · exact .inl (parseAig_sound h).1
  · split at h
    · obtain ⟨hd, body, h1, h2⟩ := parseAag_encodes h
      exact .inr ⟨_, hd, body, ‹_›, h1, h2⟩
    · cases h

/-- Print a circuit in ASCII format. -/
def aagText (a : Aiger) : String :=
  let hd := a.header.take 5 ++ ((a.header.drop 5).reverse.dropWhile (· == 0)).reverse
  let short := fun (l : List Nat) => if l.length == 3 && l.getLastD 1 == 0 then l.take 2 else l
  let row := fun (l : List Nat) => " ".intercalate (l.map toString) ++ "\n"
  let body := a.render
  "aag " ++ row hd ++ String.join ((body.take a.numInputs).map row) ++
    String.join (((body.drop a.numInputs).take a.numLatches).map fun l => row (short l)) ++
    String.join ((body.drop (a.numInputs + a.numLatches)).map row)

/-! ## CNF files -/

def words (s : String) : List String := (s.splitOn " ").filter (!·.isEmpty)

/-- The header and the remaining tokens of a DIMACS file. -/
def dimacsTokens (text : String) : List String × List String :=
  let lines := (text.splitOn "\n").filter fun l => !l.startsWith "c"
  let isHead := fun (l : String) => l.startsWith "p"
  ((lines.filter isHead).flatMap words, (lines.filter (!isHead ·)).flatMap words)

/-- A literal in DIMACS notation: CNF variable `x` is DIMACS variable `x + 1`. -/
def litText (l : Nat) : String := (if l % 2 = 1 then "-" else "") ++ toString (l / 2 + 1)

/-- `f` is what a DIMACS file says, literally. -/
def EncodesCnf (f : Cnf) (text : String) : Prop :=
  (∃ v, (dimacsTokens text).1 = ["p", "cnf", v, toString f.length]) ∧
    (dimacsTokens text).2 = f.flatMap fun c => c.map litText ++ ["0"]

/-- DIMACS integers to literals. -/
def dimacsLit (s : String) : Except String Nat := do
  if s.startsWith "-" then
    let n ← natTok (s.drop 1).toString
    if n == 0 then throw "literal 0" else return 2 * (n - 1) + 1
  else
    let n ← natTok s
    if n == 0 then throw "literal 0" else return 2 * (n - 1)

/-- Untrusted: split the tokens into clauses. -/
def clausesOf (toks : List String) : Except String Cnf := do
  let mut f : Array Clause := #[]
  let mut c : Array Nat := #[]
  for t in toks do
    if t == "0" then
      f := f.push c.toList
      c := #[]
    else c := c.push (← dimacsLit t)
  return f.toList

/-- Parse a CNF file. -/
def parseDimacs (text : String) : Except String Cnf := do
  let (head, toks) := dimacsTokens text
  let f ← clausesOf toks
  let v := head.getD 2 ""
  if head = ["p", "cnf", v, toString f.length] ∧
      toks = f.flatMap fun c => c.map litText ++ ["0"] then return f
  else throw "malformed DIMACS file"

theorem parseDimacs_encodes {text : String} {f : Cnf} (h : parseDimacs text = .ok f) :
    EncodesCnf f text := by
  unfold parseDimacs at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · rename_i hc; cases h; exact ⟨⟨_, hc.1⟩, hc.2⟩
    · cases h

/-- The usual layout of a DIMACS file: a header, then one clause per line. -/
def dimacsText (vars : Nat) (f : Cnf) : String := Id.run do
  let mut s := s!"p cnf {vars} {f.length}\n"
  for c in f do
    for l in c do
      if l % 2 == 1 then s := s.push '-'
      s := (s ++ toString (l / 2 + 1)).push ' '
    s := s ++ "0\n"
  return s

/-- Print a CNF in DIMACS format. -/
def dimacs (f : Cnf) : String :=
  dimacsText (f.foldl (fun n c => c.foldl (fun n l => max n (l / 2 + 1)) n) 0) f

/-- Untrusted: the number of variables and the clauses of a file in the usual layout. -/
partial def scanDimacs (b : ByteArray) : Nat × Cnf :=
  let v := Stream.tok true b 6
  let n := Stream.tok true b (6 + v % 256)
  (v / 512, clauses (6 + v % 256 + n % 256) #[] #[])
where
  clauses (i : Nat) (c : Array Nat) (f : Array Clause) : Cnf :=
    let t := Stream.tok true b i
    if t = 0 then f.toList
    else if t / 256 < 2 then clauses (i + t % 256) #[] (f.push c.toList)
    else clauses (i + t % 256) (c.push (t / 256 - 2)) f

/-- `file` is a DIMACS file that contains `f`. -/
def ContainsCnf (file : ByteArray) (f : Cnf) : Prop :=
  ∃ text, String.fromUTF8? file = some text ∧ ((∃ v, text = dimacsText v f) ∨ EncodesCnf f text)

/-- Parse a CNF file.  Files in the usual layout are read quickly and printed again to compare. -/
def parseCnf (file : ByteArray) : Except String Cnf :=
  match String.fromUTF8? file with
  | none => .error "not a DIMACS file"
  | some text =>
    let (v, f) := scanDimacs file
    if text = dimacsText v f then .ok f else parseDimacs text

theorem parseCnf_sound {file : ByteArray} {f : Cnf} (h : parseCnf file = .ok f) :
    ContainsCnf file f := by
  unfold parseCnf at h
  split at h
  · cases h
  · rename_i text ht
    dsimp only at h
    split at h
    · rename_i he; cases h; exact ⟨text, ht, .inl ⟨_, he⟩⟩
    · exact ⟨text, ht, .inr (parseDimacs_encodes h)⟩

/-! ## Untrusted certificate formats -/

/-- A vector of `0`, `1` and `x`; `x` is read as `0`. -/
def bitLine (s : String) : Except String (Array Bool) :=
  if s.all (fun c => c == '0' || c == '1' || c == 'x') then
    .ok (s.foldl (fun (a : Array Bool) c => a.push (c == '1')) #[])
  else .error s!"bad vector '{s}'"

/-- Parse an AIGER 1.9 witness: `1`, the property line (`b<i>b<j>...`), the initial latch vector,
one input vector per step, and `.`.
Only the first witness of the text is read. -/
def parseWitness (text : String) : Except String Witness := do
  -- skip comments and the `u<k>` progress lines of `aigbmc`
  match (text.splitOn "\n").filter (fun s => !s.startsWith "c" && !s.startsWith "u") with
  | "1" :: props :: init :: rest =>
    -- the violated properties are written without separators: `b0b3`
    let props ← match props.splitOn "b" with
      | "" :: ps => ps.mapM natTok
      | _ => throw s!"unsupported property line '{props}' in witness"
    let steps := rest.takeWhile (· != ".")
    unless rest.contains "." do throw "witness is not terminated by '.'"
    return { props, init := ← bitLine init, inputs := ← steps.mapM bitLine }
  | _ => throw "not an AIGER witness with status 1"

namespace Proof

/-- Reads the numbers of a text line; `del` is set by the letter `d`.  Returns the position of the next line. -/
partial def textLine (b : ByteArray) (i : Nat) (del : Bool) (acc : Array Int) :
    Except String (Bool × Array Int × Nat) :=
  if h : i < b.size then
    match b[i] with
    | 10 => .ok (del, acc, i + 1)
    | 32 | 13 => textLine b (i + 1) del acc
    | 100 => textLine b (i + 1) true #[]
    | 99 => skip i
    | c =>
      let start := if c == 45 then i + 1 else i
      let (n, j) := Decode.digits b start 0
      if j = start then .error s!"unexpected character in a proof at byte {i}"
      else textLine b j del (acc.push (if c == 45 then -n else n))
  else .ok (del, acc, i)
where
  skip (i : Nat) : Except String (Bool × Array Int × Nat) :=
    if h : i < b.size then if b[i] == 10 then .ok (del, acc, i + 1) else skip (i + 1)
    else .ok (del, acc, i)

/-- Reads numbers of the binary format, each preceded by its sign bit, up to the `n`-th zero. -/
partial def binaryRun (b : ByteArray) (i n : Nat) (acc : Array Int) :
    Except String (Array Int × Nat) := do
  if n = 0 then return (acc, i)
  let (x, j) ← Decode.delta b i 0 1
  binaryRun b j (if x = 0 then n - 1 else n)
    (acc.push (if x % 2 = 1 then -(x / 2 : Nat) else (x / 2 : Nat)))

/-- Is this a binary proof?  Those start with the letter of a step.  A text proof may start with the
letter `d` too, but contains only digits, blanks, `-` and `d`. -/
def isBinary (b : ByteArray) : Bool := match byte? b 0 with
  | some 97 => true
  | some 100 => b.foldl (init := false) fun r c =>
      r || !(isDigit c || c == 10 || c == 13 || c == 32 || c == 45 || c == 100)
  | _ => false

/-- Calls `step del numbers` for every step of a text or binary DRAT proof. -/
partial def forSteps {σ : Type} (b : ByteArray)
    (step : σ → Bool → Array Int → Except String σ) (init : σ) : Except String σ :=
  if isBinary b then goBinary 0 init else goText 0 init
where
  goText (i : Nat) (s : σ) : Except String σ := do
    if i ≥ b.size then return s
    let (del, xs, j) ← textLine b i false #[]
    goText j (← if xs.isEmpty then pure s else step s del xs)
  goBinary (i : Nat) (s : σ) : Except String σ := do
    match byte? b i with
    | none => return s
    | some 97 => let (xs, j) ← binaryRun b (i + 1) 1 #[]; goBinary j (← step s false xs)
    | some 100 => let (xs, j) ← binaryRun b (i + 1) 1 #[]; goBinary j (← step s true xs)
    | _ => throw s!"unexpected step in a binary proof at byte {i}"

/-- Splits off the numbers before the next zero. -/
def untilZero (xs : List Int) : Except String (List Int × List Int) :=
  match xs.span (· != 0) with
  | (ys, _ :: zs) => .ok (ys, zs)
  | _ => .error "missing terminating 0"

/-- DIMACS integers to literals.  The checker's tables have two entries per variable. -/
def lit (x : Int) : Except String Nat :=
  if x.natAbs ≥ 2 ^ 30 then .error s!"variable {x.natAbs} is out of range"
  else .ok (2 * (x.natAbs - 1) + if x < 0 then 1 else 0)

def dratStep (s : Array DratStep) (del : Bool) (xs : Array Int) :
    Except String (Array DratStep) := do
  let c ← (← untilZero xs.toList).1.mapM lit
  return s.push (if del then .del c else .add c)

end Proof

/-- The refutation in the bytes of an LRAT file, text or binary. -/
def lratFile (file : ByteArray) : UnsatProof := .file (!Proof.isBinary file) file

/-- Parse a text or binary DRAT proof. -/
def parseDrat (file : ByteArray) : Except String UnsatProof := do
  return .drat (← Proof.forSteps file Proof.dratStep #[]).toList

/-- Parse a port map: `latch <k> <top latch> <complement>`, `const <k> <value>` and
`input <k> <top literal>`, with `k` counting up in each group. -/
def parseMap (text : String) : Except String PortMap := do
  let mut m : PortMap := ⟨#[], #[]⟩
  for line in text.splitOn "\n" do
    match words line with
    | [] | "c" :: _ => continue
    | ["latch", k, i, b] =>
      unless (← natTok k) == m.latch.size do throw s!"latch {k} out of order"
      m := { m with latch := m.latch.push (← natTok i, b == "1") }
    | ["const", k, b] =>
      unless (← natTok k) == m.latch.size do throw s!"latch {k} out of order"
      -- an index that no top circuit reaches
      m := { m with latch := m.latch.push (2 ^ 62, b == "1") }
    | ["input", k, l] =>
      unless (← natTok k) == m.input.size do throw s!"input {k} out of order"
      m := { m with input := m.input.push (← natTok l) }
    | _ => throw s!"bad port map line '{line}'"
  return m

/-- Parse the certificate of a cone-of-influence reduction: the lines `latches`, `inputs` and `nodes`
with the fields of `CoiCert`.  The line `nodes` may be missing, see `CoiCert.derive`. -/
def parseCoi (full red : Aiger) (text : String) : Except String CoiCert := do
  let numbers := fun (l : String) => return (← (words l).tail.mapM natTok).toArray
  let mut latch : Option (Array Nat) := none
  let mut input : Option (Array Nat) := none
  let mut lit : Option (Array Nat) := none
  let mut rep : Array Nat := #[]
  for line in text.splitOn "\n" do
    if line.startsWith "latches" then latch := some (← numbers line)
    else if line.startsWith "inputs" then input := some (← numbers line)
    else if line.startsWith "nodes" then lit := some (← numbers line)
    else if line.startsWith "copies" then rep := ← numbers line
    else unless line.isEmpty || line.startsWith "c" do throw s!"bad line '{line.take 20}' in a reduction map"
  let some latches := latch | throw "the reduction map has no line 'latches'"
  let some inputs := input | throw "the reduction map has no line 'inputs'"
  match lit with
  | some nodes => return { latch := latches, input := inputs, lit := nodes, rep }
  | none => return CoiCert.derive full red { latch := latches, input := inputs, lit := #[] }

/-- Print the certificate of a reduction. -/
def coiText (c : CoiCert) : String :=
  let line := fun (n : String) (xs : Array Nat) =>
    xs.foldl (fun (s : String) x => s.push ' ' ++ toString x) n ++ "\n"
  line "latches" c.latch ++ line "inputs" c.input ++ line "nodes" c.lit ++
    (if c.rep.isEmpty then "" else line "copies" c.rep)

end VmcCheck
