import EcmaEngine.Model
import EcmaEngine.Profile
import EcmaParse.Es2026.Parser
import Ecma.Lower.Program
import Ecma.Machine.Run
import Host.Json
import Host.Test.Program
import Host.Test.State

/-!
# `slean-ts-run`: one test262 test at a time

Runs a script with the test host and answers in JSON (spec 004 FR18):

* `slean-ts-run --host test262 --batch` answers one request for each line of standard input:
  `{"test": …, "mode": "strict" | "non-strict" | "module", "preludes": […], "steps": …}`.
* `slean-ts-run --host test262 [--strict | --module] [--prelude <file>]… [--steps <n>] <test>` answers one
  request.

The configuration after the preludes is kept for the next request with the same ones: a configuration is a
value, so every request starts from the same one.
-/

namespace Run.Test262

open Ecma Ecma.Machine Host

/-! ## The machine -/

/-- The model: ECMA-262's data, with V8's answers where the standard leaves the choice to engines. -/
abbrev M : Model := EcmaEngine.model .v8

/-- The test host, as the machine sees it. -/
abbrev H : HostOps M := (Host.Test.environment M).toOps

/-- ES2026 with the test host's algorithms, ready to run. -/
def program? : Except String Machine.Program :=
  match Notation.Program.link [Ecma.Gen.Es2026.program, Host.Test.program] with
  | .ok p => .ok (lower p EcmaParse.Es2026.edition.ops)
  | .error (.definedTwice n) => .error s!"{Name.toString n} is defined twice"
  | .error (.notDeclared n) => .error s!"{Name.toString n} is not declared"

abbrev Conf := Config M H

/-- The configuration in which an algorithm of the host runs next, when the one before it has returned. -/
def call (P : Machine.Program) (alg : AlgId) (args : List (Value M)) (c : Conf) : Except Stop Conf :=
  match P.defs.find? alg with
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

/-- What has been run so far, or how it ended. -/
abbrev Run := Except Answer Conf

/-- Run an algorithm of the host to its end, within a budget of steps for the whole request. -/
def runAlg (P : Machine.Program) (budget : Nat) (alg : AlgId) (args : List (Value M)) (c : Conf) :
    Except Answer (Value M × Conf) :=
  let fail (c : Conf) (completion name message : String) : Except Answer (Value M × Conf) :=
    .error { completion, error := some (name, message), printed := Host.Test.printed c.host.ledger,
             steps := c.steps }
  let halt (why : Stop) (c : Conf) :=
    let (completion, name, message) := stopped why
    fail c completion name message
  match call P alg args c with
  | .error why => halt why c
  | .ok c => match Machine.run (budget - c.steps) P H c [] with
    | .done v c _ => .ok (v, c)
    | .stop why c _ => halt why c
    | .needsChoice c => fail c "unsupported" "unsupported" "choice"
    | .outOfSteps c _ => fail c "out-of-steps" "out-of-steps" ""

/-- The answer of a run that threw. -/
def thrown (completion : String) (v : Value M) (c : Conf) : Answer :=
  { completion, error := some (Host.Test.describe c.store v), printed := Host.Test.printed c.host.ledger,
    steps := c.steps }

/-- UTF-16 code units of a file. -/
def unitsOf (s : String) : List Nat := Utf16.unitsOfString s

/-- Run a script in the realm of `context`, then the jobs that are waiting. -/
def runScript (P : Machine.Program) (budget : Nat) (context : Value M) (source : List Nat) (c : Conf) :
    Except Answer Conf := do
  let (v, c) ← runAlg P budget n%"TestHost.RunScript" [context, .text (M.strOfUnits source)] c
  match v with
  | .list errors =>
    -- the source is no script: is it the grammar's doing, or an early error?
    let completion := match P.parser.parse n%"Script" 0 false source with
      | .ok _ => "early-error"
      | .error _ => "parse-error"
    throw (thrown completion ((M.elems c.store errors).headD .undefined) c)
  | .completion t v _ =>
    if Nat.beq t n%"normal" then pure ()
    else throw (thrown "throw" v c)
  | _ => pure ()
  let (_, c) ← runAlg P budget n%"TestHost.RunJobs" [] c
  match c.host.ledger.errors.getLast? with
  | some e => throw { completion := "throw", error := some (e.name, e.message),
                      printed := Host.Test.printed c.host.ledger, steps := c.steps }
  | none => pure c

/-- The configuration with a new realm, and the realm's execution context. -/
def newRealm (P : Machine.Program) (budget : Nat) : Except Answer (Value M × Conf) := do
  let c ← match Machine.start P H n%"TestHost.NewRealm" [] {} with
    | .ok c => pure c
    | .error why =>
      let (completion, name, message) := stopped why
      throw { completion, error := some (name, message), steps := 0 }
  let (v, c) ← runAlg P budget n%"TestHost.NewRealm" [] c
  match v with
  | .completion _ v _ => pure (v, c)
  | v => pure (v, c)

/-! ## Requests -/

structure Request where
  test : String
  mode : String := "non-strict"
  preludes : List String := []
  steps : Nat := 100000000

/-- Everything a request starts from: the configuration after the preludes, or the answer of the prelude
that failed. -/
structure Prepared where
  preludes : List String
  budget : Nat
  state : Except Answer (Value M × Conf)

/-- Run the preludes in a new realm. -/
def prepare (P : Machine.Program) (budget : Nat) (preludes : List String) : IO Prepared := do
  let mut state := newRealm P budget
  for file in preludes do
    if let .ok (context, c) := state then
      let source ← IO.FS.readFile file
      state := match runScript P budget context (unitsOf source) c with
        | .ok c => .ok (context, c)
        | .error a => .error { a with inFile := some file }
  return { preludes, budget, state }

/-- Answer a request. -/
def answer (P : Machine.Program) (prepared : Prepared) (r : Request) : IO Answer := do
  match prepared.state with
  | .error a => return a
  | .ok (context, c) =>
    if r.mode == "module" then
      return { completion := "unsupported", error := some ("unsupported", "modules"), steps := c.steps }
    let source ← IO.FS.readFile r.test
    let source := if r.mode == "strict" then "\"use strict\";\n" ++ source else source
    match runScript P r.steps context (unitsOf source) c with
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
    (cache : List Prepared) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  if line.trimAscii.isEmpty then return ← batch P input output cache
  let r ← IO.ofExcept (readRequest line)
  let mut cache := cache
  let prepared ← match cache.find? fun p => p.preludes == r.preludes && p.budget == r.steps with
    | some p => pure p
    | none =>
      let p ← prepare P r.steps r.preludes
      cache := (p :: cache).take kept
      pure p
  let a ← answer P prepared r
  output.putStrLn (toString a.toJson)
  output.flush
  batch P input output cache

def usage : String :=
  "usage: slean-ts-run --host test262 --batch\n" ++
  "       slean-ts-run --host test262 [--strict | --module] [--prelude <file>]... [--steps <n>] <test>"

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
    let P ← match program? with
      | .ok P => pure P
      | .error why => return ← fail why
    match args with
    | ["--batch"] =>
      batch P (← IO.getStdin) (← IO.getStdout) []
      return 0
    | args => match readArgs args { test := "" } with
      | .error why => fail why
      | .ok r =>
        let a ← answer P (← prepare P r.steps r.preludes) r
        IO.println (toString a.toJson)
        return 0
  | _ => fail "no host"
