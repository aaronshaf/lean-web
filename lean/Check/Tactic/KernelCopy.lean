import Lean

/-!
# Kernel-friendly copies of functions

`kernel_copy g := f` defines `g`, a copy of the closed function `f` that the kernel evaluates in fewer steps, and
proves `g_eq : f = g` (spec 050 FR10, spec 011 FR14). Theorems are stated with `f`; the kernel computes with `g`.

A `match` compiles to an auxiliary function around `casesOn`, which is one around the recursor, and structural
recursion to `brecOn`, which makes a table of all recursive results. The kernel unfolds every one of these layers
again at each call. A copy has recursors only, and so have the copies of the functions it calls. Arguments that
never change in a run (types, and structures of types and functions, like the model and the host) are put in once.

Nothing here is trusted: each copy is a definition of its own, with its equation, which the kernel checks. A
function that this does not work for stays as it is.

Some functions are not worth a copy, because the kernel needs too much memory to check it. A match on `n - k` for a variable `n`
is such a case: what the kernel needs grows with the number `k`, 0.7 GB for 44,032 and more than 2.5 GB for 200,000. Such
functions are named after `without`, and stay as they are with all that only they call. The command fails, and names the
function, when one reaches the memory limit that Lean runs with (`-M`; the lakefile sets it for this library).
-/

namespace Check.KernelCopy

open Lean Meta
open Lean.Meta.Simp (Result)

/-! ## What is known about the copies -/

structure Copy where
  /-- the copy -/
  name : Name
  /-- the theorem `original = copy` -/
  eq   : Name

/-- What the command knows while it runs. -/
structure State where
  /-- the copies, by the original with its static arguments and a hole for each other one; `none` for a
  function that stays as it is -/
  copies : Std.HashMap Expr (Option Copy) := {}
  /-- the originals whose copies are being made -/
  busy   : List Expr := []
  /-- the functions that stay as they are, and why -/
  stayed : Array (Name × String) := #[]
  count  : Nat := 0
  /-- the functions that the command is told to leave as they are -/
  left   : List Name := []

/-- The copies of earlier commands and of imported modules, which later ones use again. -/
initialize copiesExt : SimplePersistentEnvExtension (Expr × Copy) (Std.HashMap Expr Copy) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (key, copy) => m.insert key copy
    addImportedFn := fun all => all.foldl (init := {}) fun m es => es.foldl (init := m) fun m (key, copy) => m.insert key copy }

/-- What makes copies. The environment is the namespace of the copies. -/
abbrev CopyM := ReaderT Name <| StateRefT State MetaM

/-- The functions on natural numbers that the kernel computes itself. `Nat.log2` is not one of them. -/
def native : List Name :=
  [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.gcd, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor,
   ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.pow]

/-- Eliminators of equations: they are there for the types, and the kernel removes them in one step. -/
def kept : List Name := [``Eq.ndrec, ``Eq.mpr, ``Eq.mp, ``cast]

/-- Definitions that a copy does without, beside the auxiliary ones Lean generates. -/
def unfolded : List Name :=
  [``ite, ``dite, ``cond, ``and, ``or, ``not, ``Bool.not, ``id, ``Function.comp, ``absurd, ``Nat.blt]

def isUnfolded (n : Name) : MetaM Bool := do
  let env ← getEnv
  return (← isMatcher n) || isCasesOnLike env n || isNoConfusion env n || unfolded.contains n

/-- Whether a structure has a type among its fields: `Model`, `HostOps`. -/
partial def holdsTypes (n : Name) : MetaM Bool := do
  let env ← getEnv
  unless isStructure env n do return false
  let ctor := getStructureCtor env n
  forallTelescopeReducing ctor.type fun xs _ =>
    (xs.extract ctor.numParams xs.size).anyM fun x => do
      let t ← whnfR (← inferType x)
      if t.isSort then return true
      match t.getAppFn with
      | .const m _ => if m == n then return false else holdsTypes m
      | _ => return false

/-- Whether an argument of this type is static. -/
def isStaticType (type : Expr) : MetaM Bool := do
  let type ← whnfR type
  if type.isSort then return true
  if type.isForall then return ← forallTelescopeReducing type fun _ r => return r.isSort
  let .const n _ := type.getAppFn | return false
  return isClass (← getEnv) n || (← holdsTypes n)

/-- Whether an expression is so small that it may be there twice: an atom, or a constructor with atoms, which a
match on it takes apart. -/
partial def isSmall (e : Expr) : MetaM Bool := do
  match e with
  | .fvar _ | .bvar _ | .const .. | .lit _ | .sort _ => return true
  | _ =>
    let .const c _ := e.getAppFn | return false
    unless (← getEnv).isConstructor c do return false
    e.getAppArgs.allM fun a => do
      if ← isSmall a then return true
      return (← isType a) || (← isProof a)

/-- How often the bound variable `k` is used. -/
partial def uses (e : Expr) (k : Nat := 0) : Nat :=
  if e.looseBVarRange ≤ k then 0 else
  match e with
  | .bvar i => if i == k then 1 else 0
  | .app f a => uses f k + uses a k
  | .lam _ t b _ | .forallE _ t b _ => uses t k + uses b (k + 1)
  | .letE _ t v b _ => uses t k + uses v k + uses b (k + 1)
  | .mdata _ e | .proj _ _ e => uses e k
  | _ => 0

/-- `(fun x₁ … xₙ => b) v₁ … vₙ`, with the values put in that are small or used at most once. The others stay
arguments, so that the kernel computes them once. -/
def settle (e : Expr) : MetaM Expr := do
  unless e.getAppFn.isLambda do return e
  go e.getAppFn e.getAppArgs.toList #[] #[]
where
  go (f : Expr) (vs : List Expr) (xs kept : Array Expr) : MetaM Expr := do
    match f, vs with
    | .lam n t b bi, v :: vs => do
      if uses b ≤ 1 || (← isSmall v) then go (b.instantiate1 v) vs xs kept
      else withLocalDecl n bi t fun x => go (b.instantiate1 x) vs (xs.push x) (kept.push v)
    | f, vs => return mkAppN (← mkLambdaFVars xs (f.beta vs.toArray)) kept

def value? (n : Name) (us : List Level) : MetaM (Option Expr) := do
  let some info := (← getEnv).find? n | return none
  unless info.hasValue do return none
  return some (← instantiateValueLevelParams info us)

/-! ## Equations

A `Result` is an expression and a proof that the original is equal to it; without a proof, they are the same by
computation. -/

/-- `fun x => a = fun x => b`, from a proof of `a = b`. The functions are written out: when the kernel compares a
function with a call that lacks an argument, it computes that call. -/
def extend (x h : Expr) : MetaM Expr := do
  let some (β, a, b) := (← whnfR (← inferType h)).eq? | throwError "not an equation"
  let α ← inferType x
  return mkAppN (.const ``funext [← getLevel α, ← getLevel β])
    #[α, ← mkLambdaFVars #[x] β, ← mkLambdaFVars #[x] a, ← mkLambdaFVars #[x] b, ← mkLambdaFVars #[x] h]

/-- `fun x => a = fun x => b` -/
def underBinder (x : Expr) (r : Result) : MetaM Result := do
  let expr ← mkLambdaFVars #[x] r.expr
  match r.proof? with
  | none => return { expr }
  | some h => return { expr, proof? := some (← extend x h) }

/-- `f a = g a` -/
def applyTo (r : Result) (a : Expr) : MetaM Result := do
  match r.proof? with
  | none => return { expr := .app r.expr a }
  | some h => return { expr := .app r.expr a, proof? := some (← mkCongrFun h a) }

/-- `congr`, for a function from `α` to `β`. -/
def congruent (α β : Expr) (f : Result) (a : Expr) (r : Result) (h : Expr) : MetaM Result := do
  let g ← f.getProof
  let lhs ← match f.proof? with
    | none => pure f.expr
    | some p =>
      let some (_, l, _) := (← whnfR (← inferType p)).eq? | throwError "not an equation"
      pure l
  let h := mkAppN (.const ``congr [← getLevel α, ← getLevel β]) #[α, β, lhs, f.expr, a, r.expr, g, h]
  return { expr := .app f.expr r.expr, proof? := some h }

/-- `f a₁ … aₙ = g b₁ … bₙ`. An argument that a type depends on stays as it is. -/
def congruence (fn : Result) (args : Array Expr) (results : Array Result) : MetaM Result := do
  let mut out := fn
  let mut type ← inferType fn.expr
  for h : i in [0:args.size] do
    let r := results[i]!
    unless type.isForall do type ← whnf type
    let .forallE _ d b _ := type | throwError "too many arguments for {fn.expr}"
    -- a type may only seem to depend on the argument
    let b ← if b.hasLooseBVars then Core.betaReduce b else pure b
    match r.proof? with
    | some h =>
      if b.hasLooseBVars then
        out ← applyTo out args[i]
        type := b.instantiate1 args[i]
      else
        out ← congruent d b out args[i] r h
        type := b
    | none =>
      out ← applyTo out r.expr
      type := b.instantiate1 r.expr
  return out

/-! ## Decisions by a `Bool` -/

theorem ite_bool.{u} {α : Sort u} (b : Bool) (h : Decidable (b = true)) (t e : α) :
    @ite α (b = true) h t e = Bool.rec (motive := fun _ => α) e t b := by
  cases b <;> simp

theorem decide_bool (b : Bool) (h : Decidable (b = true)) : @decide (b = true) h = b := by
  cases b <;> simp

/-- `if b then t else e` and `decide b`, for a `Bool`, as a match on `b` itself: the proposition `b = true` and its
instance are not looked at, so `b` can become a copy. -/
def decision? (e : Expr) : MetaM (Option Result) := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  let some at_ := (if fn.isConstOf ``ite && args.size ≥ 5 then some 1
    else if fn.isConstOf ``Decidable.decide && args.size == 2 then some 0 else none) | return none
  let some (_, b, t) := args[at_]!.eq? | return none
  unless t.isConstOf ``Bool.true do return none
  if at_ == 0 then return some { expr := b, proof? := some (mkApp2 (mkConst ``decide_bool) b args[1]!) }
  let #[α, _, h, t, e] := args.extract 0 5 | return none
  let motive := .lam `x (mkConst ``Bool) α .default
  let choice := mkApp4 (mkConst ``Bool.rec fn.constLevels!) motive e t b
  let mut r : Result := { expr := choice, proof? := some (mkApp5 (mkConst ``ite_bool fn.constLevels!) α b h t e) }
  for a in args.extract 5 args.size do r ← applyTo r a
  return some r

/-! ## Recursors -/

/-- A recursor applied to a constructor, one step of it. -/
def reduceRec? (e : Expr) : MetaM (Option Expr) := do
  let .const n us := e.getAppFn | return none
  let some (.recInfo r) := (← getEnv).find? n | return none
  let args := e.getAppArgs
  let some major := args[r.getMajorIdx]? | return none
  let major : Expr := match major.consumeMData with
    | .lit (.natVal 0) => mkConst ``Nat.zero
    | .lit (.natVal (k + 1)) => mkApp (mkConst ``Nat.succ) (mkRawNatLit k)
    | m => m
  let .const c _ := major.getAppFn | return none
  let some rule := r.rules.find? (·.ctor == c) | return none
  let fields := major.getAppArgs
  if fields.size < rule.nfields then return none
  let rhs := rule.rhs.instantiateLevelParams r.levelParams us
  let rhs := rhs.beta (args.extract 0 (r.numParams + r.numMotives + r.numMinors))
  let rhs := rhs.beta (fields.extract (fields.size - rule.nfields) fields.size)
  return some (rhs.beta (args.extract (r.getMajorIdx + 1) args.size))

/-- Which motive the result of a recursor has. -/
def majorMotive (r : RecursorVal) : Nat :=
  match r.name with
  | .str t "rec" => (r.all.findIdx? (· == t)).getD 0
  | .str _ s => r.all.length + ((s.drop 4).toNat?.getD 1) - 1
  | _ => 0

/-- The recursor with a given motive, among those of a group of types. -/
def recursorOf (r : RecursorVal) (motive : Nat) : Name :=
  if h : motive < r.all.length then mkRecName r.all[motive]
  else .str r.all.head! ("rec_" ++ toString (motive - r.all.length + 1))

/-- For each minor of a recursor, the motive its result has. -/
def minorMotives (r : RecursorVal) : MetaM (Array Nat) :=
  forallBoundedTelescope r.type (some (r.numParams + r.numMotives + r.numMinors)) fun xs _ => do
    let motives := xs.extract r.numParams (r.numParams + r.numMotives)
    (xs.extract (r.numParams + r.numMotives) xs.size).mapM fun m => do
      forallTelescope (← inferType m) fun _ target => return (motives.findIdx? (· == target.getAppFn)).getD 0

/-- What a minor premise is about: its constructor with its fields, and the recursive results it gets, each with its
motive and the field it is for. -/
structure Case where
  motive : Nat
  whole  : Expr
  fields : Array Expr
  rest   : Array (Nat × Expr)

/-- Take a minor premise of a recursor apart. `ms` are its motives. -/
def caseOf (ms bs : Array Expr) (target : Expr) : MetaM Case := do
  let some motive := ms.findIdx? (· == target.getAppFn) | throwError "a minor premise without a motive"
  let mut fields := #[]
  let mut rest := #[]
  for b in bs do
    let t ← inferType b
    match ms.findIdx? (· == t.getAppFn) with
    | some k => rest := rest.push (k, t.appArg!)
    | none =>
      if ms.any fun m => t.containsFVar m.fvarId! then throwError "a function among the fields"
      fields := fields.push b
  return { motive, whole := target.appArg!, fields, rest }

/-! ## Groups of recursive functions -/

/-- A function of a group that is defined by structural recursion. -/
structure Member where
  name : Name
  /-- its static arguments, by position -/
  statics : Array (Option Expr)
  /-- the function of the other arguments -/
  orig : Expr
  /-- the place of the recursive argument among all, and among those that are not static -/
  recPos : Nat
  dynPos : Nat
  majorType : Expr
  /-- `f.eq_def` -/
  unfold : Name
  key : Expr
deriving Inhabited

/-- All arguments of a member: its static ones, `xs` for the others, and `major` for the recursive one. -/
def Member.args (m : Member) (xs : Array Expr) (major : Expr) : Array Expr := Id.run do
  let mut out := #[]
  let mut j := 0
  for s in m.statics do
    match s with
    | some a => out := out.push a
    | none => out := out.push (if j == m.dynPos then major else xs[j]!); j := j + 1
  return out

/-- A member at a value of the recursive argument, as a function of the others, and its type. -/
def Member.at (m : Member) (us : List Level) (major : Expr) : MetaM (Expr × Expr) :=
  lambdaTelescope m.orig fun xs _ => do
    let others := xs.eraseIdx! m.dynPos
    for x in others do
      if (← inferType x).containsFVar xs[m.dynPos]!.fvarId! then throwError "a type depends on the recursive argument"
    let e := mkAppN (.const m.name us) (m.args xs major)
    return (← mkLambdaFVars others e, ← mkForallFVars others (← inferType e))

/-- The type of a tuple. -/
def productType (u : Level) : List Expr → Expr
  | [] => .const ``PUnit [u]
  | [t] => t
  | t :: ts => mkApp2 (.const ``PProd [u, u]) t (productType u ts)

/-- A tuple of values with their types. -/
def tuple (u : Level) : List (Expr × Expr) → Expr
  | [] => .const ``PUnit.unit [u]
  | [(v, _)] => v
  | (v, t) :: vs => mkApp4 (.const ``PProd.mk [u, u]) t (productType u (vs.map (·.2))) v (tuple u vs)

/-- The value at a place in a tuple of `n`. -/
def component (e : Expr) (place n : Nat) : Expr :=
  match n, place with
  | 0, _ | 1, _ => e
  | _ + 2, 0 => .proj ``PProd 0 e
  | n + 2, p + 1 => component (.proj ``PProd 1 e) p (n + 1)

/-- `lhs = rhs`, two tuples, from equations of their values. -/
def tupleEq (u : Level) (equations : List Expr) (lhs rhs : Expr) : MetaM Expr := do
  let proof ← match equations with
    | [] => mkEqRefl lhs
    | ps => go ps
  mkExpectedTypeHint proof (← mkEq lhs rhs)
where
  go : List Expr → MetaM Expr
    | [] => throwError "no equation"
    | [p] => return p
    | p :: ps => do
      let q ← go ps
      let some (α, a, b) := (← inferType p).eq? | throwError "not an equation"
      let some (β, c, d) := (← inferType q).eq? | throwError "not an equation"
      let pair := mkApp2 (.const ``PProd.mk [u, u]) α β
      (← congruence { expr := pair } #[a, c]
        #[{ expr := b, proof? := some p }, { expr := d, proof? := some q }]).getProof

/-- The recursive calls, as uses of the results on the fields: `(motive, field, result)`. -/
def replaceCalls (members : Array Member) (groups : Array (Array Nat)) (results : Array (Nat × Expr × Expr))
    (e : Expr) : MetaM Expr := do
  let e ← Meta.transform e (pre := fun e => do
    let .const n _ := e.getAppFn | return .continue
    let some i := members.findIdx? (·.name == n) | return .continue
    let m := members[i]!
    let args := e.getAppArgs
    unless m.recPos < args.size do return .continue
    let some (j, _, v) := results.find? fun (j, y, _) => y == args[m.recPos]! && groups[j]!.contains i
      | return .continue
    let mut others := #[]
    for h : k in [0:args.size] do
      if k != m.recPos && (m.statics[k]?.join).isNone then others := others.push args[k]
    return .visit (mkAppN (component v ((groups[j]!.findIdx? (· == i)).get!) groups[j]!.size) others))
  for m in members do
    if let some c := e.find? (·.getAppFn.isConstOf m.name) then
      throwError "a recursive call that is not on a field: {c}"
  return e

/-! ## Making copies -/

/-- The original with its static arguments, as a function of the others. -/
def original (fn : Expr) (statics : Array (Option Expr)) : MetaM Expr :=
  go fn statics.toList #[]
where
  go (f : Expr) (statics : List (Option Expr)) (xs : Array Expr) : MetaM Expr := do
    match statics with
    | [] => mkLambdaFVars xs f
    | some a :: rest => go (.app f a) rest xs
    | none :: rest =>
      let .forallE n t _ bi ← whnf (← inferType f) | throwError "not a function"
      withLocalDecl n bi t fun x => go (.app f x) rest (xs.push x)

def structural? (n : Name) : MetaM (Option Elab.Structural.EqnInfo) :=
  return Elab.Structural.eqnInfoExt.find? (← getEnv) n

/-- An original with its static arguments and a hole for each of the others. -/
def keyOf (fn : Expr) (statics : Array (Option Expr)) : Expr :=
  mkAppN fn (statics.map fun s => s.getD (.sort .zero))

def freshName (n : Name) : CopyM Name := do
  let k := (← get).count
  modify fun s => { s with count := k + 1 }
  return .num ((← read) ++ n) k

/-- Add a declaration, or throw what the kernel says against it. Lean puts an axiom in the place of a declaration that
the kernel refuses; here nothing stays of it. -/
def addChecked (decl : Declaration) : CopyM Unit := do
  let env ← getEnv
  try withOptions (Elab.async.set · false) (addDecl decl)
  catch ex => setEnv env; throw ex

def addCopy (n : Name) (orig value proof : Expr) : CopyM Copy := do
  let name ← freshName n
  addChecked <| .defnDecl
    { name, levelParams := [], type := ← inferType orig, value, hints := .abbrev, safety := .safe }
  let eq := name ++ `eq
  addChecked <| .thmDecl { name := eq, levelParams := [], type := ← mkEq orig (.const name []), value := proof }
  return ⟨name, eq⟩

mutual
/-- The kernel-friendly form of an expression. Its free variables stand for the variables bound around it. -/
partial def visit (e : Expr) : CopyM Result := do
  match e with
  | .mdata _ e => visit e
  | .lam n t b i => withLocalDecl n i t fun x => do underBinder x (← visit (b.instantiate1 x))
  | .letE n t v b _ => visitBeta (.lam n t b .default) #[v]
  | .proj s i b => do
    let r ← visit b
    match r.proof? with
    | none => match ← projectCore? r.expr i with
      | some e => visit e
      | none => return { expr := .proj s i r.expr }
    | some h =>
      let f ← withLocalDeclD `s (← inferType b) fun x => mkLambdaFVars #[x] (.proj s i x)
      return { expr := .proj s i r.expr, proof? := some (← mkCongrArg f h) }
  | .app .. | .const .. => visitApp e
  | _ => return { expr := e }

/-- An argument: types, proofs and static arguments stay as they are. -/
partial def visitArg (e : Expr) : CopyM Result := do
  if e.isFVar || e.isLit then return { expr := e }
  if (← isProof e) || (← isType e) then return { expr := e }
  if !e.hasFVar && (← isStaticType (← inferType e)) then return { expr := e }
  visit e

/-- `f args`, where `f` is a function written out. A branch with a recursive call goes where it is used, because the
call is on a field only there. -/
partial def visitBeta (f : Expr) (args : Array Expr) : CopyM Result := do
  if args.isEmpty then visit f else go f args.toList #[] #[] #[]
where
  go (f : Expr) (args : List Expr) (subst xs kept : Array Expr) : CopyM Result := do
    match f, args with
    | .lam n t b bi, a :: args => do
      let t := t.instantiateRev subst
      let busy := (← get).busy
      let calls := (a.find? fun e => busy.any (·.getAppFn == e)).isSome
      if calls || uses b ≤ 1 || (← isSmall a) || (← isProp t) || (← isStaticType t) then
        go b args (subst.push a) xs kept
      else withLocalDecl n bi t fun x => go b args (subst.push x) (xs.push x) (kept.push a)
    | f, args => do
      let mut r ← visit ((f.instantiateRev subst).beta args.toArray)
      if xs.isEmpty then return r
      for x in xs.reverse do r ← underBinder x r
      let whole ← congruence r kept (← kept.mapM visitArg)
      -- the branches that are gone may have been the ones that used an argument
      return { whole with expr := ← settle whole.expr }

partial def visitApp (e : Expr) : CopyM Result := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .lam .. => visitBeta fn args
  | .const n us =>
    if (← isProof e) || (← isType e) then return { expr := e }
    if n == ``OfNat.ofNat && args.size == 3 && args[0]!.isConstOf ``Nat then
      if let .lit l := args[1]! then return { expr := .lit l }
    if let some r ← decision? e then return ← r.mkEqTrans (← visit r.expr)
    if ← isUnfolded n then
      if let some f ← value? n us then return ← visitBeta f args
    if let some r ← reduceRec? e then return ← visit r
    match (← getEnv).find? n with
    | some (.recInfo r) => visitRec r e
    | some (.defnInfo _) =>
      if native.contains n || kept.contains n then return ← congruence { expr := fn } args (← args.mapM visitArg)
      if let some info ← getProjectionFnInfo? n then
        if let some s := args[info.numParams]? then
          return ← visitField info s (args.extract (info.numParams + 1) args.size)
      visitCall n us args
    | _ => congruence { expr := fn } args (← args.mapM visitArg)
  | .proj .. => do
    let r ← visit fn
    if r.expr.isLambda && r.proof?.isNone then return ← visitBeta r.expr args
    congruence r args (← args.mapM visitArg)
  | _ => congruence { expr := fn } args (← args.mapM visitArg)

/-- A field of a structure, applied to arguments. -/
partial def visitField (info : ProjectionFunctionInfo) (s : Expr) (args : Array Expr) : CopyM Result := do
  -- of the model, the host or an instance: what is there
  let known ← if s.hasFVar then projectCore? s info.i else projectCore? (← whnf s) info.i
  if let some v := known then return ← visitBeta v args
  congruence (← visit (.proj info.ctorName.getPrefix info.i s)) args (← args.mapM visitArg)

/-- A recursor. -/
partial def visitRec (r : RecursorVal) (e : Expr) : CopyM Result := do
  let args := e.getAppArgs
  let k := r.getMajorIdx
  let some major := args[k]? | return ← congruence { expr := e.getAppFn } args (← args.mapM visitArg)
  let more := args.extract (k + 1) args.size
  if more.size > 0 then
    if let some x ← commute r e then return x
  if let some x ← namePatterns r e.getAppFn.constLevels! args then return ← x.mkEqTrans (← visit x.expr)
  let rm ← visit major
  if rm.proof?.isNone then
    if let some e ← reduceRec? (mkAppN e.getAppFn (args.set! k rm.expr)) then return ← visit e
  let start := r.numParams + r.numMotives
  let head := mkAppN e.getAppFn (args.extract 0 start)
  let minors := args.extract start (start + r.numMinors)
  let f ← congruence { expr := head } minors (← minors.mapM visit)
  let whole ← match rm.proof? with
    | none => applyTo f rm.expr
    | some h =>
      let t ← Core.betaReduce (← inferType (mkAppN e.getAppFn (args.extract 0 (k + 1))))
      -- a type may depend on the value
      if major.hasFVar && (t.find? (· == major)).isSome then applyTo f major
      else congruent (← inferType major) t f major rm h
  congruence whole more (← more.mapM visitArg)

/-- A match whose result is applied to more arguments: they go into the branches. A default case is such an
argument: a function of a proof that no other case applies. `none` when the type of the result depends on the
value that is matched, or a branch needs a proof about it. -/
partial def commute (r : RecursorVal) (e : Expr) : CopyM (Option Result) := do
  let args := e.getAppArgs
  let .const n us := e.getAppFn | return none
  let k := r.getMajorIdx
  let major := args[k]!
  let more := args.extract (k + 1) args.size
  let start := r.numParams + r.numMotives
  let isAbout (e : Expr) : Bool := major.hasFVar && (e.find? (· == major)).isSome
  let result ← Core.betaReduce (← instantiateMVars (← inferType e))
  if isAbout result then return none
  -- a recursor into every universe, without indices
  let .inductInfo info ← getConstInfo r.all.head! | return none
  unless us.length == info.levelParams.length + 1 && r.numIndices == 0 do return none
  let u ← getLevel result
  unless r.numMotives == 1 || Level.isEquiv us.head! u do return none
  let owners ← minorMotives r
  let mi := majorMotive r
  let proofs ← (Array.range more.size).filterM fun i => isProof more[i]!
  for i in proofs do
    for m in [0:r.numMinors] do
      if owners[m]! == mi then
        let needed ← lambdaTelescope args[start + m]! fun bs b => do
          let some x := bs[bs.size - more.size + i]? | return true
          return bs.size < more.size || b.containsFVar x.fvarId!
        if needed then return none
  let majorType ← inferType major
  let motives := args.extract r.numParams start
  let motive : Expr := .lam `t majorType result .default
  let head := mkAppN (.const n (u :: us.tail!)) (args.extract 0 r.numParams ++ motives.set! mi motive)
  let oldFn := mkAppN e.getAppFn (args.extract 0 k)
  -- a variable for each argument; one that only waits for a proof stands for its value
  let rec bind (i : Nat) (xs repl vals : Array Expr) : CopyM (Option Result) := do
    if h : i < more.size then
      let a := more[i]
      if let .lam h p d bi := a then
        if (← isProp p) && !d.hasLooseBVar 0 then
          let d := d.lowerLooseBVars 1 1
          return ← withLocalDeclD `other (← inferType d) fun x =>
            bind (i + 1) (xs.push x) (repl.push (.lam h p x bi)) (vals.push d)
      let t ← Core.betaReduce (← inferType a)
      if (← isProp t) || (← isStaticType t) || (← isSmall a) then return ← bind (i + 1) xs (repl.push a) vals
      if isAbout t then return none
      withLocalDeclD `x t fun x => bind (i + 1) (xs.push x) (repl.push x) (vals.push a)
    else
      -- the branches with the arguments in them
      let mut t ← whnfCore (← inferType head)
      let mut minors : Array Expr := #[]
      for m in [0:r.numMinors] do
        let .forallE _ mt b _ := t | return none
        let minor ← forallTelescope mt fun bs _ => do
          let b := args[start + m]!.beta bs
          mkLambdaFVars bs (← if owners[m]! == mi then Core.betaReduce (b.beta repl) else pure b)
        minors := minors.push minor
        t ← whnfCore (b.instantiate1 minor)
      let newFn := mkAppN head minors
      -- a proof among the arguments becomes a hypothesis about the variable
      let about (t e : Expr) : Expr := e.replace fun s => if s == major then some t else none
      let proof ← byCases r us args majorType fun t => do
        let rec go (i : Nat) (vars hs : Array Expr) : MetaM Expr := do
          if h : i < proofs.size then
            withLocalDeclD `h (about t (← inferType repl[proofs[i]]!)) fun h =>
              go (i + 1) (vars.set! proofs[i] h) (hs.push h)
          else mkForallFVars hs (← mkEq (mkAppN (.app oldFn t) vars) (.app newFn t))
        go 0 (repl.map (about t)) #[]
      let r1 : Result := { expr := .app newFn major, proof? := some (mkAppN proof (#[major] ++ proofs.map (more[·]!))) }
      let mut out ← r1.mkEqTrans (← visit (.app newFn major))
      for x in xs.reverse do out ← underBinder x out
      let whole ← congruence out vals (← vals.mapM visitArg)
      return some { whole with expr := ← settle whole.expr }
  bind 0 #[] #[] #[]

/-- `∀ t, statement t`, where the statement is an equation, under hypotheses perhaps, that holds by computation in
each case for `t`. `args` are those of the recursor in a match on such a `t`. -/
partial def byCases (r : RecursorVal) (us : List Level) (args : Array Expr) (majorType : Expr)
    (statement : Expr → MetaM Expr) : MetaM Expr := do
  let motive ← withLocalDeclD `t majorType fun t => do mkLambdaFVars #[t] (← statement t)
  let motives := (args.extract r.numParams (r.numParams + r.numMotives)).mapIdx fun i m =>
    if i == majorMotive r then motive else match m with
      | .lam n t _ bi => .lam n t (.const ``True []) bi
      | m => m
  let head := mkAppN (.const r.name (.zero :: us.tail!)) (args.extract 0 r.numParams ++ motives)
  let mut t ← whnfCore (← inferType head)
  let mut minors : Array Expr := #[]
  for _ in [0:r.numMinors] do
    let .forallE _ mt b _ := t | throwError "not a minor premise"
    let minor ← forallTelescope mt fun bs target => do
      match target.headBeta.eq? with
      | some (_, _, rhs) => mkLambdaFVars bs (← mkEqRefl rhs)
      | none => mkLambdaFVars bs (.const ``True.intro [])
    minors := minors.push minor
    t ← whnfCore (b.instantiate1 minor)
  return mkAppN head minors

/-- A match on a variable `y`, whose branch for `y = C ys` says `y` instead of `C ys`. A recursive function may take its
argument apart twice, and call itself on a part that it puts together again: `f (v :: vs)`. That part is a field, `y`,
which has a recursive result. `none` when no branch does so. -/
partial def namePatterns (r : RecursorVal) (us : List Level) (args : Array Expr) : CopyM (Option Result) := do
  let k := r.getMajorIdx
  let y := args[k]!
  let busy := (← get).busy.map (·.getAppFn)
  unless y.isFVar && r.numIndices == 0 && args.size == k + 1 && !busy.isEmpty do return none
  let .const _ lvls := (← whnf (← inferType y)).getAppFn | return none
  let params := (← whnf (← inferType y)).getAppArgs
  let start := r.numParams + r.numMotives
  let owners ← minorMotives r
  let head := mkAppN (.const r.name us) (args.extract 0 start)
  let mut changed := false
  let mut minors := #[]
  let mut t ← whnfCore (← inferType head)
  let mut case := 0
  for m in [0:r.numMinors] do
    let .forallE _ mt b _ := t | return none
    let minor := args[start + m]!
    let mut new := minor
    if owners[m]! == majorMotive r then
      let some rule := r.rules[case]? | return none
      case := case + 1
      if (minor.find? (busy.contains ·)).isSome then
        new ← forallTelescope mt fun bs _ => do
          let .ctorInfo c ← getConstInfo rule.ctor | return minor
          let whole := mkAppN (mkAppN (.const rule.ctor lvls) (params.extract 0 c.numParams)) (bs.extract 0 rule.nfields)
          let b ← Core.betaReduce (minor.beta bs)
          let calls := (b.find? fun e => busy.contains e.getAppFn && e.getAppArgs.contains whole).isSome
          unless calls do return minor
          mkLambdaFVars bs (b.replace fun e => if e == whole then some y else none)
    if new != minor then changed := true
    minors := minors.push new
    t ← whnfCore (b.instantiate1 minor)
  unless changed do return none
  let old := mkAppN head (args.extract start k)
  let new := mkAppN head minors
  let proof ← byCases r us args (← inferType y) fun t => mkEq (.app old t) (.app (new.replaceFVar y t) t)
  return some { expr := .app new y, proof? := some (.app proof y) }

/-- A call of a definition: of its copy, when it has one. -/
partial def visitCall (n : Name) (us : List Level) (args : Array Expr) : CopyM Result := do
  let fn := .const n us
  let some v := (← structural? n).map (·.value) <|> (← value? n us)
    | return ← congruence { expr := fn } args (← args.mapM visitArg)
  let arity ← lambdaTelescope v fun xs _ => return xs.size
  -- data that is written out once
  if args.isEmpty && arity == 0 && !(← whnf (← inferType fn)).isForall then return { expr := fn }
  -- what the type of another argument depends on is static too
  let static ← forallBoundedTelescope (← inferType fn) (some (min arity args.size)) fun xs _ => do
    let types ← xs.mapM (inferType ·)
    (xs.zip types).mapM fun (x, t) => do
      if types.any (·.containsFVar x.fvarId!) then return true
      isStaticType t
  let statics := (Array.range arity).map fun i => do
    let a ← args[i]?
    if static[i]?.getD false && !a.hasFVar then some a else none
  let results ← args.mapIdxM fun i a => do
    if (statics[i]?.join).isSome then return { expr := a } else visitArg a
  let some copy ← copyOf n us statics | return ← congruence { expr := fn } args results
  -- the equation is one of functions of the arguments that are not static
  let dynamic := (Array.range args.size).filter fun i => (statics[i]?.join).isNone
  congruence { expr := .const copy.name [], proof? := some (.const copy.eq []) }
    (dynamic.map (args[·]!)) (dynamic.map (results[·]!))

/-- The copy of a definition with these static arguments, made when it is asked for the first time. -/
partial def copyOf (n : Name) (us : List Level) (statics : Array (Option Expr)) : CopyM (Option Copy) := do
  let key := keyOf (.const n us) statics
  if (← get).busy.contains key || (← get).left.contains n then return none
  if let some c := (← get).copies[key]? then return c
  let busy := (← get).busy
  modify fun s => { s with busy := key :: s.busy }
  let c ← try makeCopy n us statics key catch ex => do
    let why ← ex.toMessageData.toString
    modify fun s => { s with stayed := s.stayed.push (n, why) }
    pure none
  modify fun s => { s with busy, copies := s.copies.insert key c }
  return c

partial def makeCopy (n : Name) (us : List Level) (statics : Array (Option Expr)) (key : Expr) :
    CopyM (Option Copy) := do
  if us.any (·.hasParam) then throwError "universe parameters"
  let orig ← original (.const n us) statics
  if orig.hasFVar then throwError "free variables"
  if ← isProp (← inferType orig) then return none
  if let some info ← structural? n then
    copyGroup info us statics
    return (← get).copies[key]?.join
  let some v ← value? n us | return none
  let opaque_ := [``WellFounded.fix, ``Acc.rec, ``Classical.choice]
  if (v.find? fun e => opaque_.any e.isConstOf).isSome then throwError "it does not compute by recursors"
  let r ← lambdaTelescope orig fun xs e => do
    let mut r ← visitBeta v e.getAppArgs
    for x in xs.reverse do r ← underBinder x r
    return r
  return some (← addCopy n orig r.expr (← r.getProof))

/-- The functions of a group that is defined by structural recursion, for the static arguments of one of them. -/
partial def membersOf (info : Elab.Structural.EqnInfo) (us : List Level) (statics : Array (Option Expr)) :
    CopyM (Array Member) := do
  let some first := info.declNames.findIdx? (· == info.declName) | throwError "not in its own group"
  -- the static arguments by their places among those that are the same in every call
  let mut fixed : Std.HashMap Nat Expr := {}
  for h : i in [0:statics.size] do
    if let some a := statics[i] then
      let some k := info.fixedParamPerms.perms[first]![i]?.join | throwError "a static argument changes"
      fixed := fixed.insert k a
  info.declNames.mapIdxM fun i name => do
    let some info' ← structural? name | throwError "no recursion for {name}"
    let perm := info.fixedParamPerms.perms[i]!
    let arity ← lambdaTelescope info'.value fun xs _ => return xs.size
    let statics := (Array.range arity).map fun j => do fixed[← perm[j]?.join]?
    let orig ← original (.const name us) statics
    if orig.hasFVar then throwError "free variables"
    let recPos := info'.recArgPos
    if (statics[recPos]?.join).isSome then throwError "the recursive argument is static"
    let dynPos := ((Array.range recPos).filter fun j => (statics[j]?.join).isNone).size
    let majorType ← lambdaTelescope orig fun xs _ => do
      let t ← whnf (← inferType xs[dynPos]!)
      if t.hasFVar then throwError "the type of the recursive argument depends on others"
      return t
    let some unfold ← getUnfoldEqnFor? name (nonRec := true) | throwError "no equation for {name}"
    return { name, statics, orig, recPos, dynPos, majorType, unfold, key := keyOf (.const name us) statics }

/-- Make the copies of a group of functions defined by structural recursion, with one recursor for all of them.
Every argument but the recursive one is an argument of the recursor's result, so that the branches are closed
terms, which the kernel does not copy when it calls the function. -/
partial def copyGroup (info : Elab.Structural.EqnInfo) (us : List Level) (statics : Array (Option Expr)) :
    CopyM Unit := do
  let members ← membersOf info us statics
  modify fun s => { s with busy := (members.map (·.key)).toList ++ s.busy }
  -- the recursor that has a motive for the type of each member's recursive argument
  let mut found : Option (RecursorVal × List Level × Array Expr) := none
  for m in members do
    let .const c lvls := m.majorType.getAppFn | throwError "not an inductive type"
    let .inductInfo ind ← getConstInfo c | throwError "not an inductive type"
    let .recInfo r ← getConstInfo (mkRecName c) | throwError "no recursor"
    if (found.map (·.1.numMotives)).getD 0 < r.numMotives then
      found := some (r, lvls, m.majorType.getAppArgs.extract 0 ind.numParams)
  let some (r, lvls, params) := found | throwError "no recursor"
  unless r.numIndices == 0 do throwError "a type with indices"
  let u ← getLevel (← members[0]!.at us (← mkFreshExprMVar members[0]!.majorType)).2
  let recFn (l : Level) (j : Nat) := mkAppN (.const (recursorOf r j) (l :: lvls)) params
  let minorTypes {α : Type} (l : Level) (k : Array Expr → Array Expr → CopyM (Array α)) : CopyM (Array α) := do
    forallBoundedTelescope (← inferType (recFn l 0)) (some r.numMotives) fun ms rest => do
      let mut types := #[]
      let mut t := rest
      for _ in [0:r.numMinors] do
        let .forallE _ mt b _ ← whnf t | throwError "not a minor premise"
        types := types.push mt
        t := b
      k ms types
  let motiveTypes ← minorTypes u fun ms _ => ms.mapM fun m => do
    let .forallE _ t _ _ ← whnf (← inferType m) | throwError "not a motive"
    return t
  let groups ← motiveTypes.mapM fun t =>
    (Array.range members.size).filterM fun i => isDefEq members[i]!.majorType t
  let motives ← motiveTypes.mapIdxM fun j t => withLocalDeclD `t t fun x => do
    let types ← groups[j]!.mapM fun i => return (← members[i]!.at us x).2
    mkLambdaFVars #[x] (productType u types.toList)
  -- each branch, and for each member the equation that says it is that branch at the constructor
  let branches ← minorTypes u fun ms types => types.mapM fun mt => forallTelescope mt fun bs target => do
    branch us u members groups motives (← caseOf ms bs target)
  let minors := branches.map (·.1)
  let recAt (j : Nat) (t : Expr) := mkAppN (recFn u j) (motives ++ minors ++ #[t])
  let tupleAt (j : Nat) (t : Expr) : MetaM Expr := do
    return tuple u (← groups[j]!.mapM fun i => members[i]!.at us t).toList
  -- by induction, the members are the recursor's result
  let motives0 ← motiveTypes.mapIdxM fun j t => withLocalDeclD `t t fun x => do
    mkLambdaFVars #[x] (← mkEq (← tupleAt j x) (recAt j x))
  let minors0 ← minorTypes .zero fun ms types => types.mapIdxM fun i mt => forallTelescope mt fun bs target => do
    let c ← caseOf ms bs target
    let rec go (k : Nat) (hyps : Array Expr) : CopyM Expr := do
      if h : k < c.rest.size then
        let (j, y) := c.rest[k]
        withLocalDeclD `ih (motives0[j]!.beta #[y]) fun h => go (k + 1) (hyps.push h)
      else
        let f := minors[i]!.beta c.fields
        let onFields ← c.rest.mapM fun (j, y) => tupleAt j y
        let lhs ← tupleAt c.motive c.whole
        let p ← tupleEq u ((branches[i]!.2.map fun p => p.beta c.fields).toList) lhs (f.beta onFields)
        let results := (c.rest.zip hyps).map fun ((j, y), h) => { expr := recAt j y, proof? := some h }
        let p ← match (← congruence { expr := f } onFields results).proof? with
          | none => pure p
          | some h => mkEqTrans p (← mkExpectedTypeHint h (← mkEq (f.beta onFields) (recAt c.motive c.whole)))
        mkLambdaFVars (c.fields ++ hyps) (← mkExpectedTypeHint p (← mkEq lhs (recAt c.motive c.whole)))
    go 0 #[]
  for h : i in [0:members.size] do
    let m := members[i]
    let some j := groups.findIdx? (·.contains i) | throwError "no motive for {m.name}"
    let place := (groups[j]!.findIdx? (· == i)).get!
    let (value, proof) ← lambdaTelescope m.orig fun xs _ => do
      let t := xs[m.dynPos]!
      let others := xs.eraseIdx! m.dynPos
      let whole := recAt j t
      let value ← mkLambdaFVars xs (mkAppN (component whole place groups[j]!.size) others)
      let pick ← withLocalDeclD `p (← inferType whole) fun p => mkLambdaFVars #[p] (component p place groups[j]!.size)
      let mut q ← mkCongrArg pick (mkAppN (recFn .zero j) (motives0 ++ minors0 ++ #[t]))
      for x in others do q ← mkCongrFun q x
      for x in xs.reverse do q ← extend x q
      return (value, q)
    let copy ← addCopy m.name m.orig value proof
    modify fun s => { s with copies := s.copies.insert m.key (some copy) }

/-- One branch of the recursor for a group: for each member with this motive, its value at the constructor, where the
recursive calls are the results on the fields. Then the equations of the members at the constructor and those values,
with the members themselves on the fields. -/
partial def branch (us : List Level) (u : Level) (members : Array Member) (groups : Array (Array Nat))
    (motives : Array Expr) (c : Case) : CopyM (Expr × Array Expr) :=
  go 0 #[]
where
  go (k : Nat) (vals : Array Expr) : CopyM (Expr × Array Expr) := do
    if h : k < c.rest.size then
      let (j, y) := c.rest[k]
      withLocalDeclD `ih (motives[j]!.beta #[y]) fun v => go (k + 1) (vals.push v)
    else
      let results ← groups[c.motive]!.mapM fun i => do
        let m := members[i]!
        lambdaTelescope m.orig fun xs _ => do
          let others := xs.eraseIdx! m.dynPos
          let h := mkAppN (.const m.unfold us) (m.args xs c.whole)
          let some (_, lhs, rhs) := (← instantiateMVars (← inferType h)).eq? | throwError "not an equation"
          let r ← visit rhs
          let mut p ← match r.proof? with
            | none => mkExpectedTypeHint h (← mkEq lhs r.expr)
            | some h1 => mkEqTrans h h1
          for x in others.reverse do p ← extend x p
          let e ← replaceCalls members groups (c.rest.zipWith (fun (j, y) v => (j, y, v)) vals) r.expr
          return (← mkLambdaFVars others e, ← mkForallFVars others (← inferType e), ← mkLambdaFVars c.fields p)
      let value := tuple u (results.map fun (v, t, _) => (v, t)).toList
      return (← mkLambdaFVars (c.fields ++ vals) value, results.map (·.2.2))
end

/-! ## The command -/

/-- Whether to say which functions stayed as they are. -/
register_option kernelCopy.verbose : Bool := {
  defValue := false
  descr := "say which functions `kernel_copy` left as they are, and why"
}

/-- `without h, …`: the functions that `kernel_copy` leaves as they are. -/
syntax withoutClause := " without " ident,+

open Elab Command Term in
/-- `kernel_copy g := f` defines `g`, a copy of the closed function `f` that the kernel evaluates in fewer steps,
and proves `g_eq : f = g`. The copies of the functions that `f` calls are in the namespace `g`. With `without h, …` after it,
`h` stays as it is, and what only `h` calls. -/
elab doc?:(docComment)? "kernel_copy " id:ident " := " f:term left:(withoutClause)? : command => liftTermElabM do
  let name := (← getCurrNamespace) ++ id.getId
  let e ← instantiateMVars (← elabTermAndSynthesize f none)
  if e.hasMVar || e.hasFVar then throwError "`kernel_copy` needs a closed function"
  let left ← match left with
    | none => pure []
    | some left => match left with
      | `(withoutClause| without $names,*) =>
        names.getElems.toList.mapM fun name => realizeGlobalConstNoOverloadWithInfo name.raw
      | _ => throwErrorAt left "not a list of functions"
  let before := copiesExt.getState (← getEnv)
  let known := before.fold (init := {}) fun m key copy => m.insert key (some copy)
  let (r, s) ← (visitArg e).run name |>.run { copies := known, left }
  if let some (n, _) := s.stayed.find? fun (_, why) => (why.splitOn "excessive memory").length > 1 then
    throwError "the kernel needs too much memory to check a copy of {n}: name it after `without`"
  for (key, copy) in s.copies do
    if let some copy := copy then
      unless before.contains key do modifyEnv (copiesExt.addEntry · (key, copy))
  let type ← inferType e
  addDecl <| .defnDecl { name, levelParams := [], type, value := r.expr, hints := .abbrev, safety := .safe }
  addDecl <| .thmDecl
    { name := name.appendAfter "_eq", levelParams := [], type := ← mkEq e (.const name []), value := ← r.getProof }
  if let some doc := doc? then addDocString name (← `(binderIdent| _)) doc
  if kernelCopy.verbose.get (← getOptions) then
    for (n, why) in s.stayed do logInfo m!"{n} stays as it is: {why}"

end Check.KernelCopy
