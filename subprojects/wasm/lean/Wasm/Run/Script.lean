import Wasm.Binary.Modules
import Wasm.Machine.Instance
import Wasm.Text.Parser
import Wasm.Validation.Modules

/-!
# Scripts

The commands of the core suite (`interpreter/README.md` of the specification's repository): modules, their instances under names, calls, and assertions on what comes of them. A script is read with the text format's own tokens, and
its commands build on each other, so one state goes through all of them (spec 016 FR8).

An answer has the name of the condition that failed, as the library has it. Which conditions the suite's words mean is not said here, but where answers are judged.
-/

namespace Wasm.Script

open Machine hiding Store Config
open Text

/-- The name of a condition and what it is about, as Lean writes it, without the name of its type. -/
def nameOf {α : Type} [Repr α] (why : α) : String :=
  match ((repr why).pretty (width := 100000)).splitOn " " with
  | [] => ""
  | first :: rest => " ".intercalate ((first.splitOn ".").getLastD "" :: rest)

/-- What came of a command. -/
inductive Said where
  | done
  | values (vs : List Val)
  | trap (why : Trap)
  | exhausted
  | exception
  /-- The condition, and how the source goes on from there, if it is a text. -/
  | malformed (why : String) (source : List Char)
  | invalid (why : Validation.Invalid)
  | unlinkable (why : LinkError)
  /-- It took more steps than a command may take. -/
  | tooLong
  /-- The machine has no rule for something, or the script names something that is not there. -/
  | broken (what : String)

/-- The state of a script. Names are of the script, and the newest one counts. -/
structure State where
  store : Machine.Store := {}
  modules : List (Option Name × Module) := []
  instances : List (Option Name × Nat) := []
  registered : List (Name × Nat) := []

/-! ## Values -/

/-- A value that a script writes. -/
def value : Node → Except Fault Val
  | .list source inside => match inside with
    | [.atom ⟨"ref.extern", _, _⟩, n] => (P.answer (natural 32 [n])).map fun (n, _) => .REF_EXTERN (.REF_HOST_ADDR n.toNat)
    | [.atom ⟨"ref.host", _, _⟩, n] => (P.answer (natural 32 [n])).map fun (n, _) => .REF_HOST_ADDR n.toNat
    | .atom ⟨"ref.null", _, _⟩ :: _ => .ok .REF_NULL_ADDR
    | _ => match P.answer (oneFolded ⟨{}, [], []⟩ [.list source inside]) with
      | .ok ([.CONST nt c], _) => .ok (.CONST nt c)
      | .ok ([.VCONST vt c], _) => .ok (.VCONST vt c)
      | .ok _ => .error ⟨.unexpectedToken "(", source⟩
      | .error e => .error e
  | .atom t => .error ⟨.unexpectedToken t.text, t.source⟩

/-! ## Commands -/

/-- Steps in one command. -/
def mostSteps : Nat := 200000000

/-- Room for so many frames, pages and entries of tables. -/
def profile : Machine.Profile := { Machine.Profile.deterministic with frames := some 10000, pages := some 65536, entries := some 10000000 }

/-- To its end, in so many steps at most. Of the configurations that a choice can lead to, `pick` takes one. -/
def toEnd (P : Machine.Profile) (pick : List Machine.Config → Option Machine.Config) (steps : Nat) (c : Machine.Config) : Machine.Store × Said :=
  match Machine.run P pick steps c with
  | .done s o => (s, match o with
    | .values vs => .values vs
    | .trap why => .trap why
    | .exception _ => .exception
    | .exhausted => .exhausted)
  | .stuck what => (c.store, .broken s!"the machine has no rule for {what}")
  | .step c => (c.store, .tooLong)
  | .host _ _ c => (c.store, .broken "nobody answers for the host")
  | .ask _ => (c.store, .broken "nothing to choose from")

/-- To the end of a command, with the first of the choices. -/
def finish (c : Machine.Config) : Machine.Store × Said := toEnd profile List.head? mostSteps c

def State.instance? (st : State) (name : Option Name) : Option Nat := match name with
  | none => st.instances.head?.map (·.2)
  | some _ => (st.instances.find? (·.1 == name)).map (·.2)

def State.exported (st : State) (i : Nat) (name : Name) : Option ExternAddr := do ((← st.store.instances[i]?).exports.find? (·.NAME == name)).map (·.ADDR)

/-- An instance of a module, with what is registered under the names of its imports. -/
def State.instantiate (st : State) (name : Option Name) (m : Module) : State × Said :=
  match m.imports.mapM fun i => do st.exported (← st.registered.lookup i.name) i.name_2 with
  | none => (st, .unlinkable .missing)
  | some imports => match Machine.instantiate profile st.store m imports with
    | .error (.stuck what) => (st, .broken what)
    | .error why => (st, .unlinkable why)
    | .ok (i, c) => match finish c with
      | (s, .values _) => ({ st with store := s, instances := (name, i) :: st.instances }, .done)
      | (s, said) => ({ st with store := s }, said)

/-- The bytes of the strings that are left. -/
def bytesOf (nodes : List Node) : List Byte := nodes.flatMap fun
  | .atom ⟨_, .string bytes, _⟩ => bytes
  | _ => []

/-- What a module's command has: a module in one of its three forms, whether it is only defined, and its name. -/
structure Definition where
  only : Bool
  name : Option Name
  module_ : Except Said Module

/-- What is wrong with a text, and where. -/
def refused (e : Fault) : Said := .malformed (nameOf e.why) e.source

def definition (nodes : List Node) : Definition :=
  let (only, rest) := match nodes with
    | .atom ⟨"definition", _, _⟩ :: rest => (true, rest)
    | nodes => (false, nodes)
  let (name, body) := id? rest
  let read : Except Said Module := match body with
    | .atom ⟨"binary", _, _⟩ :: strings => match Binary.decode ⟨(bytesOf strings).toArray⟩ {} with
      | .ok m => .ok m
      | .error (.malformed why _) => .error (.malformed (nameOf why) [])
      | .error .tooManyLocals => .error (.malformed (nameOf Wasm.Malformed.tooManyLocals) [])
    | .atom ⟨"quote", _, _⟩ :: strings => match String.fromUTF8? ⟨(bytesOf strings).toArray⟩ with
      | none => .error (.malformed (nameOf Text.Malformed.utf8) [])
      | some text => match nodesOf text.toList >>= moduleOfNodes with
        | .ok (_, m) => .ok m
        | .error e => .error (refused e)
    | body => (P.answer (moduleOf body)).mapError refused
  ⟨only, name, do
    let m ← read
    match validate m with
    | .ok _ => .ok m
    | .error why => .error (.invalid why)⟩

/-- `invoke` and `get`. -/
def State.act (st : State) : Node → State × Said
  | .list _ (.atom ⟨word, _, _⟩ :: rest) =>
    let (id, rest) := id? rest
    match P.answer (Text.name rest), st.instance? id with
    | .ok (name, arguments), some i => match st.exported i name, word with
      | some (.FUNC a), "invoke" => match arguments.mapM value with
        | .error e => (st, .broken e.why.text)
        | .ok vs => match Machine.invoke st.store a vs with
          | none => (st, .broken "the function takes other arguments")
          | some c => let (s, said) := finish c; ({ st with store := s }, said)
      | some (.GLOBAL a), "get" => (st, match st.store.globals[a]? with
        | some g => .values [g.VALUE]
        | none => .broken "the global is not in the store")
      | _, _ => (st, .broken s!"nothing is exported as {String.ofList name}")
    | _, _ => (st, .broken "no module has an instance of this name")
  | node => (st, .broken s!"this is no action: {String.ofList (node.source.take 20)}")

/-- What comes of a command, and the state behind it. An assertion says what came of what it is about. -/
def State.command (st : State) : Node → State × Said
  | .list source (.atom ⟨word, _, _⟩ :: rest) => match word with
    | "module" => match rest with
      | .atom ⟨"instance", _, _⟩ :: rest =>
        let (first, rest) := id? rest
        let (second, _) := id? rest
        let (name, of_) := match second with
          | none => (none, first)
          | some _ => (first, second)
        match (match of_ with | none => st.modules.head? | some _ => st.modules.find? (·.1 == of_)) with
        | some (_, m) => st.instantiate name m
        | none => (st, .broken "there is no module of this name")
      | rest => let d := definition rest
        match d.module_ with
        | .error said => (st, said)
        | .ok m =>
          let st := { st with modules := (d.name, m) :: st.modules }
          if d.only then (st, .done) else st.instantiate d.name m
    | "register" => match P.answer (Text.name rest) with
      | .ok (name, rest) => match st.instance? (id? rest).1 with
        | some i => ({ st with registered := (name, i) :: st.registered }, .done)
        | none => (st, .broken "no module has an instance of this name")
      | .error e => (st, .broken e.why.text)
    | "invoke" | "get" => st.act (.list source (.atom ⟨word, .word, source⟩ :: rest))
    | "assert_return" | "assert_exhaustion" | "assert_exception" | "assert_trap" | "assert_unlinkable" => match rest with
      | .list s (.atom ⟨"module", k, s'⟩ :: inside) :: _ => ofModule st (.list s (.atom ⟨"module", k, s'⟩ :: inside))
      | action :: _ => st.act action
      | [] => (st, .broken "an assertion about nothing")
    | "assert_malformed" | "assert_invalid" => match rest with
      | .list _ (.atom ⟨"module", _, _⟩ :: inside) :: _ => (st, match (definition inside).module_ with
        | .error said => said
        | .ok _ => .done)
      | _ => (st, .broken "an assertion about nothing")
    | _ => (st, .broken s!"nobody knows {word}")
  | node => (st, .broken s!"this is no command: {String.ofList (node.source.take 20)}")
where
  /-- An assertion on a module that is instantiated. The instance has no name, and is not the newest one afterwards. -/
  ofModule (st : State) : Node → State × Said
    | .list _ (_ :: inside) => match (definition inside).module_ with
      | .error said => (st, said)
      | .ok m => let (st', said) := st.instantiate none m; ({ st with store := st'.store }, said)
    | _ => (st, .broken "an assertion about nothing")

/-- The words that begin a declaration of a module. -/
def isDeclaration : Node → Bool
  | .list _ (.atom ⟨word, _, _⟩ :: _) => ["type", "rec", "import", "func", "table", "memory", "tag", "global", "export", "start", "elem", "data"].contains word
  | _ => false

/-- The declarations of a module can stand in a script by themselves. Then those that follow each other are one module. -/
def gather : (acc : List Node) → List Node → List Node
  | acc, [] => acc.reverse
  | acc, n :: ns => if isDeclaration n then match acc with
      | .list s (.atom ⟨"module", .opening, s'⟩ :: inside) :: acc => gather (.list s (.atom ⟨"module", .opening, s'⟩ :: (inside ++ [n])) :: acc) ns
      | acc => gather (.list n.source [.atom ⟨"module", .opening, n.source⟩, n] :: acc) ns
    else gather (n :: acc) ns

/-- The commands of a script. -/
def commandsOf (source : List Char) : Except Fault (List Node) := (nodesOf source).map (gather [])

end Wasm.Script
