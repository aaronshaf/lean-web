import Lean

/-!
# What the theorems of the repository rest on (spec 005 FR2, FR6)

`cargo xtask axioms` runs this file with groups of modules on standard input: one module per line,
a blank line between groups. The modules of a group are imported together; the module of an
executable is a group of its own, because two of them would both declare `main`. The arguments are
the names of the overrides that `docs/compiled-overrides.md` lists (spec 005 FR5).

It prints one line per fact, with tabs between the fields:

* `theorem  <module>  <name>  <axioms, separated by commas>` for every theorem written in a source file;
* `wrong  <module>  <name>  <what is wrong with it>` for everything the specs forbid.

It follows every constant that a statement or a proof uses, in the declarations the kernel checked;
it does not use what Lean records about them on the side.
-/

open Lean Std

namespace Axioms

/-- The axioms a theorem may rest on (spec 005 FR2). -/
def allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]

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
  else none

/-- `unsafe` or `partial`: a definition the kernel cannot unfold. -/
def notTotal? (env : Environment) (name : Name) (info : ConstantInfo) : Option String :=
  if info.isUnsafe then some "is `unsafe`"
  else if (info matches .opaqueInfo _) && env.contains (Compiler.mkUnsafeRecName name) then
    some "is `partial`"
  else none

/-- Tactics and code generation: modules under a `Meta/` or `Tactic/` directory (spec 003 FR4). -/
def isTactic (module : Name) : Bool :=
  module.getPrefix.components.any [`Meta, `Tactic].contains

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

/-- One group of modules. `seen` holds the constants of the groups before it. -/
unsafe def group (modules : Array Name) (listed : NameSet) (seen : IO.Ref NameHashSet) : IO Unit := do
  let env ← importModules (modules.map ({ module := · })) {} (loadExts := true)
  let mut ours : NameHashSet := {}
  let mut mine : Array (Name × Name × ConstantInfo) := #[]
  for module in env.header.moduleNames, data in env.header.moduleData do
    if modules.contains module then
      for name in data.constNames, info in data.constants do
        ours := ours.insert name
        unless (← seen.get).contains name do mine := mine.push (module, name, info)
  let written := fun name => (declRangeExt.find? (level := .server) env name).isSome
  let theorems := mine.filter fun (_, _, info) => info matches .thmInfo _
  let isTheorem : NameHashSet := theorems.foldl (·.insert ·.2.1) {}
  let usedBy := explore env (mine.map (·.2.1))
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
  -- An axiom is wrong wherever it is, and so is an override that is not listed, outside tactic
  -- code; anything else is wrong where a theorem reaches it.
  for name in constants do
    let some info := env.find? name | continue
    let module := (env.getModuleIdxFor? name).elim .anonymous (env.header.moduleNames[·]!)
    let isAxiom := (info matches .axiomInfo _) && !allowed.contains name
    let override := if ours.contains name && !listed.contains name then overridden? env name else none
    let some fault := (if isAxiom then some "is an axiom" else notTotal? env name info <|> override)
      | continue
    let next := reaching usedBy name
    let users := mine.filterMap fun (_, user, _) =>
      if next.contains user && (isAxiom || isTheorem.contains user) then some user else none
    let wrong := fun what => fact ["wrong", module.toString, name.toString, s!"{fault}{what}"]
    if let some first := users.find? written <|> users[0]? then
      let more := if users.size == 1 then "" else s!", and by {users.size - 1} more"
      wrong s!", reached by {way next first name}{more}"
    else if isAxiom && ours.contains name then
      wrong ": an assumption is a hypothesis (spec 005 FR4)"
    else if override.isSome && !isTactic module then
      wrong ", and docs/compiled-overrides.md does not list it (spec 005 FR5)"
  seen.modify fun s => ours.fold (·.insert ·) s

end Axioms

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let listed := args.foldl (init := ({} : NameSet)) fun s name => s.insert name.toName
  let seen ← IO.mkRef ({} : NameHashSet)
  for lines in (← (← IO.getStdin).readToEnd).splitOn "\n\n" do
    let modules := (lines.splitOn "\n").filter (!·.isEmpty) |>.map String.toName
    unless modules.isEmpty do
      -- An import uses this up, so every group needs its own.
      enableInitializersExecution
      Axioms.group modules.toArray listed seen
  return 0
