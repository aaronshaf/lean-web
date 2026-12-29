import Lean
import Std

/-!
# What the theorems of the repository rest on (spec 005 FR2, FR6, FR15)

`cargo xtask axioms` runs this program with modules on standard input, one per line, which it imports
together. The module of an executable gets a process of its own, because two of them would both declare
`main`. The arguments are the names of the overrides that `docs/compiled-overrides.md` lists (spec 005 FR5).

It is compiled, and it imports once. Lean maps the files of a library into memory at the addresses they were
made for; where something is already, it reads a copy instead. That happens to all of Lean's library in
`lean --run` of a program that imports `Lean`, and again at each import after the first, for over 2 GB.

It prints one line per fact, with tabs between the fields:

* `theorem  <module>  <name>  <axioms, separated by commas>` for every theorem written in a source file;
* `wrong  <module>  <name>  <what is wrong with it>` for everything the specs forbid;
* `silent  <module>  <name>  <function>` for every definition that uses a function which goes on silently outside of the bounds.

It follows every constant that a statement or a proof uses, in the declarations the kernel checked;
it does not use what Lean records about them on the side.
-/

open Lean Std

namespace Axioms

/-- The axioms a theorem may rest on (spec 005 FR2). They are Lean's own: one of ours with such a name says what it likes. -/
def allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]

/-- A module that ships with Lean, by its name, and is not one of those that are looked at. -/
def isLeans (modules : Array Name) (module : Name) : Bool :=
  [`Init, `Std, `Lean].contains module.getRoot && !modules.contains module

/-- The constants a declaration mentions. -/
def uses (info : ConstantInfo) : Array Name :=
  let type := info.type.getUsedConstants
  match info with
  | .defnInfo v | .thmInfo v | .opaqueInfo v => type ++ v.value.getUsedConstants
  | .inductInfo v => type ++ v.ctors
  | .ctorInfo v => type.push v.induct
  | .recInfo v => v.rules.foldl (init := type) fun all r => all ++ r.rhs.getUsedConstants
  | .axiomInfo _ | .quotInfo _ => type

/-- A definition whose compiled code is not its own: the kernel and a run may see different things. -/
def overridden? (env : Environment) (name : Name) : Option String :=
  if let some other := Compiler.getImplementedBy? env name then
    -- Lean gives this one to every inductive type.
    if name.getString! == "ctorIdx" && other == name ++ `_impl then none
    else some s!"is `implemented_by {other}`"
  else if isExtern env name then some "is `extern`"
  -- It has the value that another one gives when the program starts, and is this definition only for the kernel.
  else if let some other := getInitFnNameFor? env name then some s!"is `init {other}`"
  else none

/-- `unsafe` or `partial`: a definition the kernel cannot unfold. -/
def notTotal? (env : Environment) (name : Name) (info : ConstantInfo) : Option String :=
  if info.isUnsafe then some "is `unsafe`"
  else if (info matches .opaqueInfo _) && env.contains (Compiler.mkUnsafeRecName name) then
    some "is `partial`"
  else none

/-- Functions of Lean's library whose compiled code goes on silently outside of the bounds: a read gives 0 and a write does nothing. A
check that has programs end at their first panic, as spec 004 FR4 does, sees nothing of it. `x[i]!` on the same types panics. -/
def silent : Array Name :=
  #[``ByteArray.get!, ``ByteArray.set!, ``FloatArray.get!, ``FloatArray.set!, ``ByteSlice.get!, ``Subarray.get!]

/-- The name that is in the source of what Lean makes of a definition: `loop` for `loop._unsafe_rec` and `loop._f`, and `word` for the
`_private.Crypto.Bytes.0.word` of a private one. A name that nobody has written stays as it is. -/
def inSource (name : Name) : Name :=
  let isMade := fun | .str _ s => s.startsWith "_" | _ => false
  let own := (((privateToUserName? name).getD name).components.takeWhile (!isMade ·)).foldl (· ++ ·) .anonymous
  if own.isAnonymous then name else own

/-- Tactics and code generation: modules under a `Meta/` or `Tactic/` directory (spec 003 FR4). -/
def isTactic (module : Name) : Bool :=
  module.getPrefix.components.any [`Meta, `Tactic].contains

/-- An axiom that Lean's own library has for its compiler, `lcProof` below every `unsafeCast` among them. The kernel refuses it in
every declaration that is not `unsafe` itself, so no theorem can rest on one. -/
def isOfCompiler (isLeans : Bool) (info : ConstantInfo) : Bool :=
  (info matches .axiomInfo _) && info.isUnsafe && isLeans

/-- For each constant that `roots` reach, the constants that mention it. -/
def explore (env : Environment) (roots : Array Name) : HashMap Name (Array Name) := Id.run do
  let mut seen : NameHashSet := {}
  let mut usedBy : HashMap Name (Array Name) := {}
  let mut stack := roots
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | continue
    for other in uses info do
      usedBy := usedBy.alter other fun users => some ((users.getD #[]).push name)
      unless seen.contains other do stack := stack.push other
  return usedBy

/-- Everything that reaches `target`, each with the next constant on the shortest way there. -/
def reaching (usedBy : HashMap Name (Array Name)) (target : Name) : HashMap Name Name := Id.run do
  let mut next : HashMap Name Name := {}
  let mut frontier := #[target]
  while !frontier.isEmpty do
    let mut far := #[]
    for name in frontier do
      for user in usedBy.getD name #[] do
        unless user == target || next.contains user do
          next := next.insert user name
          far := far.push user
    frontier := far
  return next

/-- The way from `name` to `target`, as `reaching` found it. -/
partial def way (next : HashMap Name Name) (name target : Name) : String :=
  if name == target then s!"`{name}`" else
    match next[name]? with
    | some step => s!"`{name}` → {way next step target}"
    | none => s!"`{name}`"

def fact (fields : List String) : IO Unit := IO.println ("\t".intercalate fields)

/-- Print the facts about `modules`. -/
def judge (modules : Array Name) (listed : NameSet) : IO Unit := do
  let env ← importModules (modules.map ({ module := · })) {}
  let mut ours : NameHashSet := {}
  let mut mine : Array (Name × Name × ConstantInfo) := #[]
  for module in env.header.moduleNames, data in env.header.moduleData do
    if modules.contains module then
      for name in data.constNames, info in data.constants do
        ours := ours.insert name
        mine := mine.push (module, name, info)
  let written := fun name => (declRangeExt.find? (level := .server) env name).isSome
  let theorems := mine.filter fun (_, _, info) => info matches .thmInfo _
  let isTheorem : NameHashSet := theorems.foldl (·.insert ·.2.1) {}
  let usedBy := explore env (mine.map (·.2.1))
  -- What the listed overrides run in place of their definitions, with all that it uses.
  let run := listed.toList.toArray.filterMap (Compiler.getImplementedBy? env)
  let isRun := let below := explore env run; fun name => run.contains name || below.contains name
  -- Every constant there is to judge: what is declared here, and what that uses.
  let mut constants := mine.map (·.2.1)
  for (name, _) in usedBy do
    unless ours.contains name do constants := constants.push name
  let mut axioms := #[]
  for name in constants do
    if env.find? name matches some (.axiomInfo _) then
      axioms := axioms.push (name, reaching usedBy name)
  for (module, name, _) in theorems do
    if written name then
      let its := axioms.filterMap fun (ax, next) => if next.contains name then some ax.toString else none
      fact ["theorem", module.toString, name.toString, ",".intercalate (its.qsort (· < ·)).toList]
  -- A theorem is not run, and may say something about them. Private definitions of two modules can have one name.
  let mut said : Std.HashSet (Name × Name × Name) := {}
  for (module, name, info) in mine.filter (·.2.2 matches .defnInfo _ | .opaqueInfo _) do
    for other in silent.filter (uses info).contains do
      unless said.contains (module, inSource name, other) do
        said := said.insert (module, inSource name, other)
        fact ["silent", module.toString, (inSource name).toString, other.toString]
  -- An axiom is wrong wherever it is, and so is an override that is not listed, outside tactic
  -- code; anything else is wrong where a theorem reaches it.
  for name in constants do
    let some info := env.find? name | continue
    let module := (env.getModuleIdxFor? name).elim .anonymous (env.header.moduleNames[·]!)
    let isLeans := isLeans modules module
    let isAxiom := (info matches .axiomInfo _) && !(allowed.contains name && isLeans)
    let override := if ours.contains name && !listed.contains name then overridden? env name else none
    let some fault := (if isAxiom then some "is an axiom" else notTotal? env name info <|> override)
      | continue
    let next := reaching usedBy name
    -- What a listed override runs may be `unsafe`, and rest on what the compiler has for that.
    let isExcused := fun user (own : ConstantInfo) => isOfCompiler isLeans info && own.isUnsafe && isRun user
    let users := mine.filterMap fun (_, user, own) =>
      if next.contains user && ((isAxiom && !isExcused user own) || isTheorem.contains user) then some user else none
    let wrong := fun what => fact ["wrong", module.toString, name.toString, s!"{fault}{what}"]
    if let some first := users.find? written <|> users[0]? then
      let more := if users.size == 1 then "" else s!", and by {users.size - 1} more"
      wrong s!", reached by {way next first name}{more}"
    else if isAxiom && ours.contains name then
      wrong ": an assumption is a hypothesis (spec 005 FR4)"
    else if override.isSome && !isTactic module then
      wrong ", and docs/compiled-overrides.md does not list it (spec 005 FR5)"

end Axioms

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let listed := args.foldl (init := ({} : NameSet)) fun s name => s.insert name.toName
  let lines := (← (← IO.getStdin).readToEnd).splitOn "\n"
  Axioms.judge ((lines.filter (!·.isEmpty)).map String.toName).toArray listed
  return 0
