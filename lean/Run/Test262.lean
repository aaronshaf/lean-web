import EcmaEngine.Model
import EcmaEngine.Profile
import EcmaParse.Es2026.AnnexB.Parser
import Ecma.Lower.Program
import Ecma.Machine.Run
import Host.Json
import Host.Test.Program
import Host.Test.Laws

/-!
# `slean-ts-run`: one test262 test at a time

Runs a script with the test host and answers in JSON (spec 004 FR18):

* `slean-ts-run --host test262 [--profile <name>] --batch` answers one request for each line of standard input:
  `{"test": …, "mode": "strict" | "non-strict" | "module", "preludes": […], "steps": …}`.
* `slean-ts-run --host test262 [--profile <name>] [--strict | --module] [--prelude <file>]… [--steps <n>] <test>`
  answers one request.

`--profile` says whose answers a run gives where the standard leaves the choice to engines (spec 012 FR8): those of an
engine, or what test262 asserts, which is what a run without it gives (spec 002 FR1).

The configuration after the preludes is kept for the next request with the same ones: a configuration is a
value, so every request starts from the same one. The files of the modules that a test imports are the only
choices of a run; `drive` reads them.
-/

namespace Run.Test262

open Ecma Ecma.Machine Host
open EcmaEngine (Profile)

/-! ## The machine -/

variable {p : Profile}

/-- The model: ECMA-262's data, with the answers of a profile (spec 012 FR8). -/
abbrev M (p : Profile) : Model := EcmaEngine.model p

/-- The test host, as the machine sees it. -/
abbrev H (p : Profile) : HostOps (M p) := (Host.Test.host (M p)).toOps

/-- ES2026 and the test host's algorithms, ready to run. A profile says whether Annex B is on, as engines have it (spec
012 FR9): then the program and its parser are the ones with the annex. -/
def program? (p : Profile) : Except String Machine.Program :=
  let (es, parser) := match p.annexB with
    | true => (Ecma.Gen.Es2026.AnnexB.program, EcmaParse.Es2026.AnnexB.edition.ops)
    | false => (Ecma.Gen.Es2026.program, EcmaParse.Es2026.edition.ops)
  match Notation.Program.link [es, Host.Test.program] with
  | .ok p => .ok (lower p parser)
  | .error (.definedTwice n) => .error s!"{Name.toString n} is defined twice"
  | .error (.notDeclared n) => .error s!"{Name.toString n} is not declared"

abbrev Conf (p : Profile) := Config (M p) (H p)

/-- The configuration in which an algorithm of the host runs next, when the one before it has returned. -/
def call (P : Machine.Program) (alg : AlgId) (args : List (Value (M p))) (c : Conf p) : Except Stop (Conf p) :=
  match P.def? alg with
  | some (.proc p) => match bindArgs false p.params args c.store with
    | .ok vs σ => .ok { c with frames := [.alg alg 0 (initialLocals vs p.size) 0], store := σ }
    | .fail why _ => .error (why.stop alg 0)
  | _ => .error (.unsupported alg)

/-! ## Answers -/

/-- An answer of the protocol. -/
structure Answer where
  completion : String
  /-- The prelude that the completion comes from. -/
  inFile : Option String := none
  error : Option (String × String) := none
  printed : List String := []
  steps : Nat

/-- What an asynchronous test said it did: `$DONE` prints one of two texts (test262's
`harness/doneprintHandle.js`). -/
def async (printed : List String) : Json :=
  if printed.any (·.startsWith "Test262:AsyncTestFailure:") then .str "failed"
  else if printed.contains "Test262:AsyncTestComplete" then .str "done"
  else .null

def Answer.toJson (a : Answer) : Json :=
  .obj [("completion", .str a.completion), ("in", a.inFile.elim .null .str),
    ("error", a.error.elim .null fun (name, message) =>
      .obj [("name", .str name), ("message", .str message)]),
    ("printed", .arr (a.printed.map .str)), ("async", async a.printed), ("steps", .num a.steps)]

/-- The step of an algorithm, as the standard numbers it. -/
def showStep (step : Nat) : String :=
  let rec digits : Nat → Nat → List Nat → List Nat
    | 0, _, acc => acc
    | _, 0, acc => acc
    | f + 1, n, acc => digits f (n / 256) (n % 256 :: acc)
  ".".intercalate ((digits 16 step []).map toString)

/-- How a run that did not finish is reported: `completion` and an error that says why. -/
def stopped : Stop → String × String × String
  | .assertionFailed alg step => ("assert-failed", "Assert", s!"{Name.toString alg}, step {showStep step}")
  | .limit which => ("limit", "limit", Name.toString which)
  | .invalidChoice => ("limit", "limit", "choice")
  | .unsupported what => ("unsupported", "unsupported", Name.toString what)
  -- the transcription or the machine has no meaning for this step yet, so it is no answer
  | .stuck alg step why =>
    ("unsupported", "stuck", s!"{Name.toString alg}, step {showStep step}: {Name.toString why}")

/-! ## Running -/

/-- What a request does: it may read files, and it stops with an answer when a part of it does not end
normally. -/
abbrev Run := ExceptT Answer IO

/-- A result that ends a request. -/
def fail {α : Type} (c : Conf p) (completion name message : String) : Run α :=
  throw { completion, error := some (name, message), printed := Host.Test.printed c.host.ledger,
          steps := c.steps }

/-- The answer of a run that threw. -/
def thrown {α : Type} (completion : String) (v : Value (M p)) (c : Conf p) : Run α :=
  let (name, message) := Host.Test.describe c.store v
  fail c completion name message

/-- The time of a run, for `Date`: it starts at the same moment every time and moves on a microsecond with every step, so
that a run can be repeated. -/
def clock (c : Conf p) : Choice := .now (1700000000000000000 + 1000 * c.steps)

/-- A random number for `Math.random`, from the number of the step (splitmix64). -/
def randomBits (c : Conf p) : Choice :=
  let z := (c.steps.toUInt64 + 1) * 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  .random (z ^^^ (z >>> 31))

/-- Run until the machine stops. Where the host waits for a file, read it. The other choices of this host are the time and
random numbers, and they follow from the step, so the same files give the same run. -/
partial def drive (P : Machine.Program) (budget : Nat) (c : Conf p) (choices : List Choice) :
    IO (RunResult (M p) (H p)) := do
  match Machine.run (budget - c.steps) P (H p) c choices with
  | .needsChoice c => match c.host.reading with
    | some (read, path) =>
      let result ← try pure (.ok (← IO.FS.readBinFile path)) catch _ => pure (.error "ENOENT")
      drive P budget c [.io read result]
    | none =>
      let steps := c.steps
      match Machine.run 1 P (H p) c [clock c] with
      -- It is not the time that this step asks for.
      | .stop .invalidChoice c _ => if c.steps == steps then drive P budget c [randomBits c] else return .needsChoice c
      | .outOfSteps c _ => drive P budget c []
      | r => return r
  | r => return r

/-- Run an algorithm of the host to its end, within a budget of steps for the whole request. -/
def runAlg (P : Machine.Program) (budget : Nat) (alg : AlgId) (args : List (Value (M p))) (c : Conf p) :
    Run (Value (M p) × Conf p) := do
  let halt (why : Stop) (c : Conf p) : Run (Value (M p) × Conf p) :=
    let (completion, name, message) := stopped why
    fail c completion name message
  match call P alg args c with
  | .error why => halt why c
  | .ok c => match ← drive P budget c [] with
    | .done v c _ => return (v, c)
    | .stop why c _ => halt why c
    | .needsChoice c => fail c "unsupported" "unsupported" "choice"
    | .outOfSteps c _ => fail c "out-of-steps" "out-of-steps" ""

/-- UTF-16 code units of a text. -/
def unitsOf (s : String) : List Nat := Utf16.unitsOfString s

/-- A text as a String of the machine. -/
def strOf (s : String) : Value (M p) := .str ((M p).strOfUnits (unitsOf s))

/-- The answer for a source text with errors: are they the grammar's doing, or early errors? -/
def refused {α : Type} (P : Machine.Program) (goal : Name) (source : List Nat) (errors : Ref) (c : Conf p) :
    Run α :=
  let completion := match P.parser.parse goal 0 false source with
    | .ok _ => "early-error"
    | .error _ => "parse-error"
  thrown completion (((M p).elems c.store errors).headD .undefined) c

/-- Run the jobs that are waiting. An error that one of them did not catch ends the request. -/
def runJobs (P : Machine.Program) (budget : Nat) (c : Conf p) : Run (Conf p) := do
  let (_, c) ← runAlg P budget n%"TestHost.RunJobs" [] c
  match c.host.ledger.errors.getLast? with
  | some e => fail c "throw" e.name e.message
  | none => return c

/-- Run a script in the realm of `context`, then the jobs that are waiting. -/
def runScript (P : Machine.Program) (budget : Nat) (context : Value (M p)) (path : String) (source : List Nat)
    (c : Conf p) : Run (Conf p) := do
  let (v, c) ← runAlg P budget n%"TestHost.RunScript"
    [context, .text ((M p).strOfUnits source), strOf path] c
  match v with
  | .list errors => refused P n%"Script" source errors c
  | .completion t v _ => unless Nat.beq t n%"normal" do thrown "throw" v c
  | _ => pure ()
  runJobs P budget c

/-- What a promise was rejected with; `none` when it was not. -/
def rejection (c : Conf p) : Value (M p) → Option (Value (M p))
  | .obj o => match (M p).field c.store o n%"PromiseState" with
    | .enum state =>
      if Nat.beq state n%"rejected" then some ((M p).field c.store o n%"PromiseResult") else none
    | _ => none
  | _ => none

/-- Run a module in the realm of `context`: load the modules it imports, link it, evaluate it, and run the
jobs that are waiting. An error before the evaluation is one of the resolution (test262's phases). -/
def runModule (P : Machine.Program) (budget : Nat) (context : Value (M p)) (path : String) (source : List Nat)
    (c : Conf p) : Run (Conf p) := do
  let (v, c) ← runAlg P budget n%"TestHost.LoadMain"
    [context, .text ((M p).strOfUnits source), strOf path] c
  let main ← match v with
    | .record main => pure main
    | .list errors => refused P n%"Module" source errors c
    | _ => fail c "unsupported" "stuck" "TestHost.LoadMain"
  let module := (M p).field c.store main n%"Module"
  let loading := (M p).field c.store main n%"Promise"
  let c ← runJobs P budget c
  if let some error := rejection c loading then thrown "resolution-error" error c
  let (v, c) ← runAlg P budget n%"TestHost.LinkMain" [context, module] c
  if let .completion t v _ := v then
    unless Nat.beq t n%"normal" do thrown "resolution-error" v c
  let (evaluation, c) ← runAlg P budget n%"TestHost.EvaluateMain" [context, module] c
  let c ← runJobs P budget c
  if let some error := rejection c evaluation then thrown "throw" error c
  return c

/-- The configuration with a new realm, and the realm's execution context. -/
def newRealm (P : Machine.Program) (budget : Nat) : Run (Value (M p) × Conf p) := do
  let c ← match Machine.start P (H p) n%"TestHost.NewRealm" [] {} with
    | .ok c => pure c
    | .error why =>
      let (completion, name, message) := stopped why
      throw { completion, error := some (name, message), steps := 0 }
  let (v, c) ← runAlg P budget n%"TestHost.NewRealm" [] c
  match v with
  | .completion _ v _ => return (v, c)
  | v => return (v, c)

/-! ## Requests -/

structure Request where
  test : String
  mode : String := "non-strict"
  preludes : List String := []
  steps : Nat := 100000000

/-- Everything a request starts from: the configuration after the preludes, or the answer of the prelude
that failed. -/
structure Prepared (p : Profile) where
  preludes : List String
  budget : Nat
  state : Except Answer (Value (M p) × Conf p)

/-- Run the preludes in a new realm. -/
def prepare (p : Profile) (P : Machine.Program) (budget : Nat) (preludes : List String) : IO (Prepared p) := do
  let mut state ← (newRealm (p := p) P budget).run
  for file in preludes do
    if let .ok (context, c) := state then
      let source ← IO.FS.readFile file
      state := match ← (runScript P budget context file (unitsOf source) c).run with
        | .ok c => .ok (context, c)
        | .error a => .error { a with inFile := some file }
  return { preludes, budget, state }

/-- Answer a request. -/
def answer (P : Machine.Program) (prepared : Prepared p) (r : Request) : IO Answer := do
  match prepared.state with
  | .error a => return a
  | .ok (context, c) =>
    let source ← IO.FS.readFile r.test
    let ran := if r.mode == "module" then runModule P r.steps context r.test (unitsOf source) c
      else
        let source := if r.mode == "strict" then "\"use strict\";\n" ++ source else source
        runScript P r.steps context r.test (unitsOf source) c
    match ← ran.run with
    | .ok c => return { completion := "normal", printed := Host.Test.printed c.host.ledger,
                        steps := c.steps }
    | .error a => return a

/-! ## The command line -/

/-- A field of a JSON object. -/
def field? (j : Json) (key : String) : Option Json :=
  match j with
  | .obj fields => (fields.find? (·.1 == key)).map (·.2)
  | _ => none

def readRequest (line : String) : Except String Request := do
  let j ← Json.read line
  let some (.str test) := field? j "test" | throw "no `test`"
  let some (.str mode) := field? j "mode" | throw "no `mode`"
  let preludes ← match field? j "preludes" with
    | some (.arr items) => items.mapM fun
      | .str s => pure s
      | _ => throw "`preludes` holds something that is not a string"
    | _ => throw "no `preludes`"
  let some (.num steps) := field? j "steps" | throw "no `steps`"
  return { test, mode, preludes, steps := steps.toNat }

/-- How many prepared configurations are kept: requests with the same preludes come one after the
other. -/
def kept : Nat := 4

partial def batch (P : Machine.Program) (input : IO.FS.Stream) (output : IO.FS.Stream)
    (cache : List (Prepared p)) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  if line.trimAscii.isEmpty then return ← batch P input output cache
  let r ← IO.ofExcept (readRequest line)
  let mut cache := cache
  let prepared ← match cache.find? fun x => x.preludes == r.preludes && x.budget == r.steps with
    | some x => pure x
    | none =>
      let x ← prepare p P r.steps r.preludes
      cache := (x :: cache).take kept
      pure x
  let a ← answer P prepared r
  output.putStrLn (toString a.toJson)
  output.flush
  batch P input output cache

def usage : String :=
  "usage: slean-ts-run --host test262 [--profile <name>] --batch\n" ++
  "       slean-ts-run --host test262 [--profile <name>] [--strict | --module] [--prelude <file>]... " ++
    "[--steps <n>] <test>\n" ++
  s!"profiles: {", ".intercalate (Profile.all.map (·.1))}"

/-- Take `--profile <name>` out of the arguments. A run that names none answers as test262 asserts (spec 002 FR1). -/
def takeProfile : List String → Except String (Profile × List String)
  | "--profile" :: name :: as => match Profile.named? name with
    | some p => .ok (p, as)
    | none => .error s!"no profile is called `{name}`"
  | a :: as => do
    let (p, as) ← takeProfile as
    return (p, a :: as)
  | [] => .ok (.test262, [])

/-- The arguments after `--host test262`, in the one-shot form. -/
def readArgs : List String → Request → Except String Request
  | [], r => if r.test.isEmpty then .error "no test" else .ok r
  | "--strict" :: as, r => readArgs as { r with mode := "strict" }
  | "--module" :: as, r => readArgs as { r with mode := "module" }
  | "--prelude" :: f :: as, r => readArgs as { r with preludes := r.preludes ++ [f] }
  | "--steps" :: n :: as, r => match n.toNat? with
    | some n => readArgs as { r with steps := n }
    | none => .error s!"`{n}` is not a number of steps"
  | a :: as, r =>
    if a.startsWith "--" || !r.test.isEmpty then .error s!"unexpected `{a}`"
    else readArgs as { r with test := a }

end Run.Test262

open Run.Test262 in
def main (args : List String) : IO UInt32 := do
  let fail (why : String) : IO UInt32 := do
    IO.eprintln s!"slean-ts-run: {why}\n{usage}"
    return 2
  match args with
  | "--host" :: "test262" :: args =>
    let (p, args) ← match takeProfile args with
      | .ok x => pure x
      | .error why => return ← fail why
    let P ← match program? p with
      | .ok P => pure P
      | .error why => return ← fail why
    match args with
    | ["--batch"] =>
      batch (p := p) P (← IO.getStdin) (← IO.getStdout) []
      return 0
    | args => match readArgs args { test := "" } with
      | .error why => fail why
      | .ok r =>
        let a ← answer P (← prepare p P r.steps r.preludes) r
        IO.println (toString a.toJson)
        return 0
  | _ => fail "no host"
