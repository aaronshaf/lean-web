import Check.Pieces
import Check.Tactic.KernelCopy
import Check.Tactic.Literal

/-!
# Following runs in the kernel

A finished check as a theorem (spec 050 FR10). `explore_runs N := S on P as Q with K in k parts` follows every run of the
program `P` in the scenario `S` with compiled code. It writes the configurations on the way as constants, and says which
theorems there are to check: that the kernel's run of `Q`, the literal program for `P`, goes from each configuration to
the next. `check_runs i of N` checks a share of them, in modules of their own, so that Lake checks several at a time and
none takes much memory. `conclude_runs N` puts them together:

`N : S.Passes Q`.

`K` is the namespace of the copies of `Pieces.steps`, `resume` and `waits` that the kernel runs (`kernel_copy`). Nothing
that compiled code computes is trusted: a wrong configuration is a theorem the kernel refuses.
-/

namespace Check.Explore

open Lean Meta Elab Command Check.Literal Check.Pieces Ecma Ecma.Machine EcmaEngine

/-- A theorem for a later module to add. -/
structure Deferred where
  /-- the `explore_runs` command it is of -/
  owner : Lean.Name
  /-- which part it is in; 0 is what puts the others together -/
  part  : Nat
  name  : Lean.Name
  type  : Expr
  value : Expr
deriving Inhabited

initialize deferredExt : SimplePersistentEnvExtension Deferred (Array Deferred) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun all => all.foldl (· ++ ·) #[] }

/-- The terms that the statements are made of. -/
structure Terms where
  model    : Expr
  host     : Expr
  program  : Expr
  scenario : Expr
  /-- the namespace of the kernel's copies -/
  copies   : Lean.Name
  profile  : Expr
deriving Inhabited

/-- The theorems, each with an estimate of what it costs the kernel, in steps of the machine. -/
abbrev ExploreM := StateT (Array (Deferred × Nat)) LitM

/-! ## Following a run with compiled code -/

section
variable {p : Profile} {H : HostOps (model p)}

/-- Where a piece of a run ends. -/
inductive Walk (p : Profile) (H : HostOps (model p)) where
  /-- after `n` steps, in the middle of a task -/
  | cut (n : Nat) (c : Config (model p) H) (cost : Nat)
  /-- the next step needs a choice -/
  | waits (n : Nat) (c : Config (model p) H)
  | over (c : Config (model p) H)
  | stopped (why : Stop)

/-- What one step costs the kernel, in ordinary steps: more when it makes many cells or parses a text. -/
def costOf (P : Program) (c d : Config (model p) H) : Nat :=
  let made := d.store.size - c.store.size
  let parses := match c.frames with
    | .alg id pc _ _ :: _ => match fetch P id pc with
      | some ⟨_, .eval _ (.parse _ _)⟩ => true
      | _ => false
    | _ => false
  if parses then 4000 else if made > 100 then 5 * made else 1

/-- At most `fuel` steps. A step that costs much is a piece of its own. -/
def walk (P : Program) : (fuel n : Nat) → Config (model p) H → Walk p H
  | 0, n, c => .cut n c n
  | fuel + 1, n, c => match Machine.step P H c with
    | .next d =>
      let cost := costOf P c d
      if cost == 1 then walk P fuel (n + 1) d
      else if n == 0 then .cut 1 d cost
      else .cut n c n
    | .needs c _ => .waits n c
    | .done _ c => .over c
    | .stop why _ => .stopped why

end

/-! ## The theorems -/

def configType (t : Terms) : Expr := mkApp2 (const ``Ecma.Machine.Config) t.model t.host

/-- `a = b : type`, by computation. -/
def byComputation (type a b : Expr) : Expr × Expr :=
  (mkApp3 (mkConst ``Eq [1]) type a b, mkApp2 (mkConst ``Eq.refl [1]) type b)

/-- A theorem for later, as a constant. -/
def defer (tag : String) (type value : Expr) (cost : Nat) : ExploreM Expr := do
  let owner ← readThe Lean.Name
  let name := (owner ++ .mkSimple tag).num (← get).size
  modify (·.push ({ owner, part := if cost == 0 then 0 else 1, name, type, value }, cost))
  return mkConst name

def Terms.copy (t : Terms) (n : String) : Expr := mkConst (t.copies ++ .mkSimple n)

def Terms.copyEq (t : Terms) (n : String) : Expr := mkConst (t.copies ++ .mkSimple (n ++ "_eq"))

/-- `Machine.step Q H` -/
def Terms.step (t : Terms) : Expr := mkApp3 (const ``Machine.step) t.model t.program t.host

def Terms.explore (t : Terms) : Expr := mkApp3 (const ``Scenario.explore) t.profile t.host t.scenario

def Terms.waiting (t : Terms) (c : Expr) : Expr := mkApp3 (const ``Check.Machine.Paused.waits) t.model t.host c

section
variable {p : Profile} {H : HostOps (model p)} [Literal H.State] [Literal H.Choice]

/-- Follow the run from `c`, whose term is `from_`, to its next pause: the configuration there, its term, the number of
steps as a term, and a proof of `Pauses`. -/
partial def follow (t : Terms) (P : Program) (size : Nat) (c : Config (model p) H) (from_ : Expr) :
    ExploreM (Config (model p) H × Expr × Expr × Expr) := do
  let some' (c : Expr) := mkApp2 (mkConst ``Option.some [0]) (configType t) c
  let piece (n : Nat) (d : Expr) (cost : Nat) : ExploreM Expr := do
    let (type, value) := byComputation (mkApp (mkConst ``Option [0]) (configType t))
      (mkApp3 (t.copy "steps") t.program (nat n) from_) (some' d)
    defer "piece" type value cost
  let after (n : Nat) (d steps q h rest : Expr) : Expr × Expr :=
    let more := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) (const ``Nat) (const ``Nat) (const ``Nat)
      (mkApp2 (mkConst ``instHAdd [0]) (const ``Nat) (const ``instAddNat)) (nat n) steps
    (more, mkAppN (const ``Pauses.piece)
      #[t.profile, t.host, t.program, from_, d, t.waiting q, nat n, steps, t.copy "steps", t.copyEq "steps", h, rest])
  match walk P size 0 c with
  | .stopped why => throwError "the run stops: {Check.Machine.describe why}"
  | .over _ => throwError "the run is over: a scenario whose runs end is not handled here yet"
  | .cut n d cost => do
    let d' ← Literal.config t.model t.host d
    let h ← piece n d' cost
    let (e, q, steps, rest) ← follow t P size d d'
    let (steps, proof) := after n d' steps q h rest
    return (e, q, steps, proof)
  | .waits n d => do
    let d' ← if n == 0 then pure from_ else Literal.config t.model t.host d
    let (type, value) := byComputation (const ``Bool) (mkApp2 (t.copy "waits") t.program d') (const ``true)
    let hw ← defer "waits" type value 1
    let here := mkAppN (const ``Pauses.wait)
      #[t.profile, t.host, t.program, d', t.copy "waits", t.copyEq "waits", hw]
    if n == 0 then return (d, d', nat 0, here)
    let h ← piece n d' n
    let (steps, proof) := after n d' (nat 0) d' h here
    return (d, d', steps, proof)
where
  mkApp6 (f a b c d e g : Expr) : Expr := mkApp (mkApp5 f a b c d e) g

/-- Follow every run from a configuration that waits for a choice. The result is a proof that it is covered. -/
partial def explore (t : Terms) (S : Scenario p H) (P : Program) (size : Nat) (c : Config (model p) H) (c' : Expr) :
    ExploreM Expr := do
  let e := t.explore
  let sys := mkApp4 (const ``Check.Machine.system) t.model t.host t.step e
  let at_ (f : Lean.Name) := mkApp4 (const f) t.model t.host e c'
  if S.explore.bad c then throwError "a run breaks the property"
  let (type, value) := byComputation (const ``Bool) (at_ ``Check.Machine.Exploration.bad) (const ``false)
  let good ← defer "good" type value 1
  let choiceType := Literal.type H.Choice
  let offers := S.explore.offers c
  let terms ← offers.mapM fun ch => (Literal.term ch : LitM Expr)
  let (type, value) := byComputation (mkApp (mkConst ``List [0]) choiceType) (at_ ``Check.Machine.Exploration.offers)
    (listOf choiceType terms)
  let hchs ← defer "offers" type value 1
  let mut followed := []
  for (ch, term) in offers.zip terms do
    let some d := resume P c ch | throwError "a choice that is offered is refused"
    let d' ← Literal.config t.model t.host d
    let (type, value) := byComputation (mkApp (mkConst ``Option [0]) (configType t))
      (mkApp3 (t.copy "resume") t.program c' term) (mkApp2 (mkConst ``Option.some [0]) (configType t) d')
    let h ← defer "resume" type value 1
    let (q, q', steps, hq) ← follow t P size d d'
    let hx ← explore t S P size q q'
    let budget := mkApp3 (const ``Check.Machine.Exploration.budget) t.model t.host e
    let (type, _) := byComputation (const ``Bool) (mkApp2 (const ``Nat.blt) steps budget) (const ``true)
    let hn := mkApp2 (mkConst ``Eq.refl [1]) (const ``Bool) (const ``true)
    let _ := type
    let next := mkAppN (const ``next_of_piece) #[t.profile, t.host, t.program, c', d', t.waiting q', steps,
      t.copy "resume", t.copyEq "resume", e, term, h, hq, hn]
    followed := followed ++ [(term, t.waiting q', next, hx)]
  -- `Follows`: for each choice, where it leads and that this is covered
  let proof := followed.foldr (init := (listOf choiceType [], const ``True.intro)) fun (ch, q, next, hx) (chs, rest) =>
    let stateType := mkApp (const ``System.State) sys
    let nextIs := mkApp3 (mkConst ``Eq [1]) (mkApp (const ``Next) stateType)
      (mkApp3 (const ``System.next) sys (t.waiting c') ch) (mkApp2 (const ``Next.state) stateType (.bvar 0))
    let pred := .lam `t stateType (mkAnd nextIs (mkApp2 (const ``Covered) sys (.bvar 0))) .default
    let exists_ := mkApp2 (mkConst ``Exists [1]) stateType pred
    let one := mkApp4 (mkConst ``Exists.intro [1]) stateType pred q
      (mkApp4 (const ``And.intro) (nextIs.instantiate1 q) (mkApp2 (const ``Covered) sys q) next hx)
    (mkApp3 (mkConst ``List.cons [0]) choiceType ch chs,
      mkApp4 (const ``And.intro) exists_ (mkApp3 (const ``Follows) sys (t.waiting c') chs) one rest)
  let value := mkAppN (const ``covered_of)
    #[t.profile, t.host, t.program, c', e, listOf choiceType terms, good, hchs, proof.2]
  defer "covered" (mkApp2 (const ``Covered) sys (t.waiting c')) value 0

/-- Everything about a scenario. The last theorem is that it passes. -/
def exploreAll (S : Scenario p H) (P : Program) (t : Terms) (size : Nat) : ExploreM Unit := do
  let start := mkApp4 (const ``Scenario.start) t.profile t.host t.scenario t.program
  let (c, c', steps, h) ← follow t P size (S.start P) start
  let hx ← explore t S P size c c'
  let type := mkApp4 (const ``Scenario.Passes) t.profile t.host t.scenario t.program
  let sys := mkApp4 (const ``Check.Machine.system) t.model t.host t.step t.explore
  let pauses (n first : Expr) :=
    mkAppN (const ``Pauses) #[t.profile, t.host, t.step, start, n, t.waiting first]
  let both (n first : Expr) := mkAnd (pauses n first) (mkApp2 (const ``Covered) sys (t.waiting first))
  let inner (n : Expr) := .lam `first (configType t) (both (n.liftLooseBVars 0 1) (.bvar 0)) .default
  let value := mkApp4 (mkConst ``Exists.intro [1]) (const ``Nat)
    (.lam `n (const ``Nat) (mkApp2 (mkConst ``Exists [1]) (configType t) (inner (.bvar 0))) .default) steps
    (mkApp4 (mkConst ``Exists.intro [1]) (configType t) (inner steps) c'
      (mkApp4 (const ``And.intro) (pauses steps c') (mkApp2 (const ``Covered) sys (t.waiting c')) h hx))
  let owner ← readThe Lean.Name
  modify (·.push ({ owner, part := 0, name := owner, type, value }, 0))

end

/-! ## The algorithms of the runs -/

/-- The algorithms among some values: what a built-in function is created for is looked up before it ever runs. -/
def algorithmsIn {M : Model} : List (Value M) → (seen : List AlgId) → List AlgId
  | [], seen => seen
  | v :: vs, seen => algorithmsIn vs <| match v with
    | .alg a | .closure a _ => if seen.contains a then seen else a :: seen
    | _ => seen

/-- The algorithms that a run looks up in at most `fuel` steps, up to its next pause, and `seen` before them. -/
def calledTo {p : Profile} {H : HostOps (model p)} (P : Program) :
    (fuel : Nat) → Config (model p) H → List AlgId → List AlgId
  | 0, _, seen => seen
  | fuel + 1, c, seen =>
    let seen := match c.frames with
      | .alg id 0 locals _ :: _ => algorithmsIn locals.toList (if seen.contains id then seen else id :: seen)
      | _ => seen
    match Machine.step P H c with
    | .next c => calledTo P fuel c seen
    | _ => seen

/-- The algorithms that the runs of `P` in a scenario look up: what `literal_program` needs for a theorem about them.
`fuel` is how many pauses there may be, and `todo` the configurations to go on from. -/
def calledFrom {p : Profile} {H : HostOps (model p)} (S : Scenario p H) (P : Program) :
    (fuel : Nat) → (todo : List (Config (model p) H)) → List AlgId → List AlgId
  | 0, _, seen | _, [], seen => seen
  | fuel + 1, c :: todo, seen =>
    let seen := calledTo P S.explore.budget c seen
    match Check.Machine.advance (Machine.step P H) S.explore.budget c with
    | .state (.waits d) => calledFrom S P fuel ((S.explore.offers d).filterMap (resume P d) ++ todo) seen
    | _ => calledFrom S P fuel todo seen

def called {p : Profile} {H : HostOps (model p)} (S : Scenario p H) (P : Program) : List AlgId :=
  calledFrom S P 10000 [S.start P] []

/-! ## The commands -/

/-- The theorems, those that cost something in `k` parts of about the same cost. -/
def inParts (k : Nat) (all : Array (Deferred × Nat)) : Array Deferred := Id.run do
  let total := all.foldl (fun n (_, cost) => n + cost) 0
  let mut seen := 0
  let mut out := #[]
  for (d, cost) in all do
    if cost == 0 then out := out.push { d with part := 0 }
    else
      out := out.push { d with part := Nat.min (seen * k / total) (k - 1) + 1 }
      seen := seen + cost
  return out

private unsafe def evalUnsafe (e : Expr) : MetaM (Terms → Nat → ExploreM Unit) := do
  evalExpr (Terms → Nat → ExploreM Unit)
    (← mkArrow (const ``Terms) (← mkArrow (const ``Nat) (mkApp (const ``ExploreM) (const ``Unit)))) e

@[implemented_by evalUnsafe]
private opaque evalExplore (e : Expr) : MetaM (Terms → Nat → ExploreM Unit)

/-- How many steps of the machine one theorem follows at most. -/
register_option explore.size : Nat := {
  defValue := 2000
  descr := "how many steps of the machine one theorem follows at most"
}

/-- `explore_runs N := S on P as Q with K in k parts`: see the head of this file. -/
elab "explore_runs " id:ident " := " s:term " on " p:term " as " q:term " with " k:ident " in " n:num " parts" : command =>
  liftTermElabM do
    let name := (← getCurrNamespace) ++ id.getId
    let scenario ← instantiateMVars (← Term.elabTermAndSynthesize s none)
    let scenarioType ← whnf (← inferType scenario)
    unless scenarioType.isAppOfArity ``Scenario 2 do throwError "not a scenario:{indentExpr scenario}"
    let #[profile, host] := scenarioType.getAppArgs | unreachable!
    let program ← Term.elabTermEnsuringType p (const ``Machine.Program)
    let literal ← instantiateMVars (← Term.elabTermEnsuringType q (const ``Machine.Program))
    let run ← mkAppOptM ``exploreAll #[some profile, some host, none, none, some scenario, some program]
    let run ← evalExplore (← instantiateMVars run)
    let model := mkApp (const ``EcmaEngine.model) profile
    let terms : Terms := { model, host, program := literal, scenario, copies := k.getId, profile }
    let ((_, theorems), _) ← ((run terms (explore.size.get (← getOptions))).run #[]).run name |>.run {}
    let parts := n.getNat
    for d in inParts parts theorems do modifyEnv (deferredExt.addEntry · d)
    let steps : Nat := theorems.foldl (fun n (_, cost) => n + cost) 0
    logInfo m!"{theorems.size} theorems, about {steps} steps"

/-- Let the kernel check a part. Following a run nests as deep as the run is long, so the limit on that is off. -/
def addDeferred (owner : Lean.Name) (part : Nat) : CoreM Unit := do
  let all := (deferredExt.getState (← getEnv)).filter fun d => d.owner == owner && d.part == part
  if all.isEmpty then throwError "there is no part {part} of {owner}"
  withOptions (maxRecDepth.set · 1000000) do
    for d in all do addDecl (.thmDecl { name := d.name, levelParams := [], type := d.type, value := d.value })

/-- The full name of an `explore_runs` command. -/
def ownerOf (id : TSyntax `ident) : CoreM Lean.Name := do
  let owners := (deferredExt.getState (← getEnv)).map (·.owner)
  let some n := [(← getCurrNamespace) ++ id.getId, id.getId].find? (owners.contains ·)
    | throwErrorAt id "no `explore_runs` command has this name"
  return n

/-- `check_runs i of N`: the kernel checks the `i`-th part of the theorems of `explore_runs N`. -/
elab "check_runs " i:num " of " id:ident : command => liftCoreM do addDeferred (← ownerOf id) i.getNat

/-- `conclude_runs N`: the theorem `N : S.Passes Q`, from all parts. -/
elab "conclude_runs " id:ident : command => liftCoreM do addDeferred (← ownerOf id) 0

end Check.Explore
