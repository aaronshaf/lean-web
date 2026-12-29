import Lean

/-!
# Whether two builds of the same modules say the same (spec 005 FR11)

`cargo xtask compare-builds` runs this program with the directories of two builds as its arguments, and with modules on standard
input, one per line. It compares every declaration of theirs: names, universe parameters, types and values with the names of
their binders, and what makes up an inductive type. The proof of a theorem may be another one; then it says where the two part. A module that begins with
`module` has its declarations in several files, and all of them are compared.

It prints one line per fact, with tabs between the fields:

* `differs  <module>  <name>  <what>` for a declaration that is another one, and for a module that is, with its own name;
* `proof  <module>  <theorem>  <places>  <first place>` for a theorem with another proof: at how many places the two part, and what the
  first one has. Where slean lists the difference, its name comes behind that; a theorem has a line for each such name, and one for the
  places that have none;
* `compared  <declarations>`, once, at the end.
-/

open Lean

namespace CompareBuilds

/-- What two terms do not have in common. Terms that say the same can have other names of binders. -/
def ofTerms (what : String) (a b : Expr) : Option String :=
  if a.equal b then none else if a == b then some s!"the names of binders in its {what}" else some s!"its {what}"

def ofRules (a b : List RecursorRule) : Bool :=
  a.length == b.length && (a.zip b).all fun (a, b) => a.ctor == b.ctor && a.nfields == b.nfields && a.rhs.equal b.rhs

/-- In what two declarations of one name are not the same. -/
def difference? (a b : ConstantInfo) : Option String :=
  if a.levelParams != b.levelParams then some "its universe parameters" else
  ofTerms "type" a.type b.type <|> match a, b with
    | .axiomInfo a, .axiomInfo b => if a.isUnsafe == b.isUnsafe then none else some "whether it is unsafe"
    | .defnInfo a, .defnInfo b =>
      if a.safety == b.safety && a.hints == b.hints && a.all == b.all then ofTerms "value" a.value b.value
      else some "how it is defined"
    | .thmInfo a, .thmInfo b => if a.all == b.all then none else some "the theorems proved with it"
    | .opaqueInfo a, .opaqueInfo b =>
      if a.isUnsafe == b.isUnsafe && a.all == b.all then ofTerms "value" a.value b.value else some "how it is defined"
    | .quotInfo a, .quotInfo b => if a.kind == b.kind then none else some "its kind"
    | .inductInfo a, .inductInfo b =>
      if a.numParams == b.numParams && a.numIndices == b.numIndices && a.all == b.all && a.ctors == b.ctors &&
          a.numNested == b.numNested && a.isRec == b.isRec && a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive then
        none
      else some "what makes up the type"
    | .ctorInfo a, .ctorInfo b =>
      if a.induct == b.induct && a.cidx == b.cidx && a.numParams == b.numParams && a.numFields == b.numFields &&
          a.isUnsafe == b.isUnsafe then
        none
      else some "what the constructor takes"
    | .recInfo a, .recInfo b =>
      if a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices && a.numMotives == b.numMotives &&
          a.numMinors == b.numMinors && a.k == b.k && a.isUnsafe == b.isUnsafe && ofRules a.rules b.rules then
        none
      else some "how the recursor computes"
    | _, _ => some "its kind"

def isAnotherProof : ConstantInfo → ConstantInfo → Bool
  | .thmInfo a, .thmInfo b => !a.value.equal b.value
  | _, _ => false

/-! ## Where two proofs part -/

/-- A place where two proofs are not the same: the constant that the two terms are an argument of, if there is one, and the terms. -/
structure Place where
  around : Option Name
  one : Expr
  other : Expr

/-- Every place where two terms part, the first one first; there is one when they are not the same. An application is taken with all of
its arguments. What a term has in several places is looked at once: written out, some of these proofs have millions of terms. -/
partial def places (a b : Expr) : Array Place := ((go none a b).run ({}, #[])).2.2
where
  go (around : Option Name) (a b : Expr) : StateM (Std.HashSet (ExprStructEq × ExprStructEq) × Array Place) Unit := do
    if a.equal b || (← get).1.contains (a, b) then return
    modify fun (seen, found) => (seen.insert (a, b), found)
    let part := modify fun (seen, found) => (seen, found.push { around, one := a, other := b })
    match a, b with
    | .lam x t u i, .lam y s v j | .forallE x t u i, .forallE y s v j =>
      if x == y && i == j then go around t s; go around u v else part
    | .letE x t p u i, .letE y s q v j =>
      if x == y && i == j then go around t s; go around p q; go around u v else part
    | .mdata m x, .mdata n y => if m == n then go around x y else part
    | .proj m i x, .proj n j y => if m == n && i == j then go around x y else part
    | .app .., .app .. =>
      let (f, xs, ys) := (a.getAppFn, a.getAppArgs, b.getAppArgs)
      if f.equal b.getAppFn && xs.size == ys.size then for x in xs, y in ys do go (f.constName? <|> around) x y else part
    | _, _ => part

/-- A term on one line, with `…` for what is deep in it. -/
def short : Nat → Expr → String
  | _, .const name _ => name.toString
  | _, .bvar i => s!"#{i}"
  | _, .lit (.natVal n) => toString n
  | _, .lit (.strVal s) => s.quote
  | _, .sort _ => "Sort"
  | 0, _ => "…"
  | depth + 1, e =>
    let short := short depth
    match e with
    | .app .. => s!"({" ".intercalate (short e.getAppFn :: e.getAppArgs.toList.map short)})"
    | .lam x t b _ => s!"(fun {x} : {short t} => {short b})"
    | .forallE x t b _ => s!"(({x} : {short t}) → {short b})"
    | .letE x _ v b _ => s!"(let {x} := {short v}; {short b})"
    | .proj type i x => s!"{short x}.({type} {i})"
    | .mdata _ x => short x
    | _ => "…"

/-- A numeral. -/
def natural? (e : Expr) : Option Nat :=
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => some n
  | _ => none

/-- The items of a list that is written out. -/
def items (list : Expr) : List Expr :=
  match list with
  | .app (.app (.app (.const ``List.cons _) _) item) more => item :: items more
  | _ => []

/-- `omega` proves that an atom is the one at its place in the list of atoms. Stock Lean's proof is `rfl`. For an atom past the tenth,
slean's is a lookup in the list and `Option.getD_some`. The atom, its place and the list are the same in both. -/
def lookupOfOmega? (stock slean : Expr) : Option String := do
  let_expr id proposition reflexivity := stock | none
  let_expr Eq _ atom looked := proposition | none
  let_expr Eq.refl _ reflected := reflexivity | none
  let_expr Lean.Omega.Coeffs.get coefficients place := looked | none
  let_expr Lean.Omega.Coeffs.ofList atoms := coefficients | none
  let_expr Eq.symm _ looked' atom' lookup := slean | none
  let_expr Lean.Omega.IntList.get atoms' place' := looked' | none
  let_expr Eq.trans _ looked'' _ _ first last := lookup | none
  let_expr id _ itself := first | none
  let_expr Eq.refl _ looked''' := itself | none
  let_expr Option.getD_some _ found _ := last | none
  let i ← natural? place
  let there ← (items atoms)[i]?
  guard (10 ≤ i && natural? place' == some i && atoms.equal atoms' && [reflected, there, atom', found].all (·.equal atom))
  guard (looked''.equal looked' && looked'''.equal looked')
  return s!"atom {i + 1} of {(items atoms).length}, {short 1 atom}, by `rfl` and by `Option.getD_some`"

/-- The differences that slean's `DIFFERENCES.md` lists and that a proof here can show: the name that each has there, and what it says
of a place where it is the reason, given stock Lean's term and slean's. -/
def listed : List (String × (Expr → Expr → Option String)) := [("`omega` looks up an atom past the tenth", lookupOfOmega?)]

/-- The places by their reason, with none for what slean does not list: how many there are, and what the first one has. -/
def reasons (places : Array Place) : Array (Option String × Nat × String) := Id.run do
  let mut reasons : Array (Option String × Nat × String) := #[]
  for { around, one, other } in places do
    let found := listed.findSome? fun (name, says?) => (says? one other <|> says? other one).map (some name, ·)
    let inside := around.elim "" fun name => s!"in `{name}`: "
    let (reason, says) := found.getD (none, s!"{inside}{short 3 one} and {short 3 other}")
    match reasons.findIdx? (·.1 == reason) with
    | some i => reasons := reasons.modify i fun (reason, count, first) => (reason, count + 1, first)
    | none => reasons := reasons.push (reason, 1, says)
  return reasons

/-! ## Two builds -/

/-- The declarations of a file: as its list has them, and as its tree of names does. -/
def declarations (data : ModuleData) : Array (Array ConstantInfo) :=
  let ofTree := data.constTrie?.map fun tree => tree.foldlM (m := Id) (fun all _ info => pure (all.push info)) #[]
  #[data.constants, Id.run (ofTree.getD #[])]

/-- How many declarations a file of a module has; what differs is printed. Another proof is told of the last file alone, which has
everything that the others have. -/
def compare (module : Name) (one other : ModuleData) (isLast : Bool) : IO Nat := do
  let imports := fun (data : ModuleData) => data.imports.map fun i => (i.module, i.importAll, i.isExported, i.isMeta)
  let mut differ : Array (Name × String) :=
    if one.isModule != other.isModule || imports one != imports other then #[(module, "what it imports")] else #[]
  let mut proofs : NameMap String := {}
  for infos in declarations one, those in declarations other do
    let mut others : Std.HashMap Name ConstantInfo := {}
    for info in those do others := others.insert info.name info
    for info in infos do
      if let some another := others[info.name]? then
        others := others.erase info.name
        if let some what := difference? info another then differ := differ.push (info.name, what)
        if let (true, .thmInfo a, .thmInfo b) := (isLast && !proofs.contains info.name, info, another) then
          let found := places a.value b.value
          if found.isEmpty && isAnotherProof info another then
            throw (IO.userError s!"nothing says where the proofs of {info.name} part")
          let lines := (reasons found).toList.map fun (reason, count, first) =>
            "\t".intercalate (["proof", module.toString, info.name.toString, toString count, first] ++ reason.toList)
          unless lines.isEmpty do proofs := proofs.insert info.name ("\n".intercalate lines)
      else differ := differ.push (info.name, "it is only in the first build")
    for (name, _) in others do differ := differ.push (name, "it is only in the second build")
  let mut told : NameSet := {}
  for (name, what) in differ do
    unless told.contains name do IO.println ("\t".intercalate ["differs", module.toString, name.toString, what])
    told := told.insert name
  for (_, lines) in proofs do IO.println lines
  return one.constants.size

/-- The files of a module: one, or for a module that begins with `module` up to three, each with more of it. -/
def read (directory : String) (module : Name) : IO (Array ModuleData) := do
  let first := modToFilePath directory module "olean"
  let more ← [OLeanLevel.server, OLeanLevel.private].filterMapM fun level => do
    let file := level.adjustFileName first
    return if ← file.pathExists then some file else none
  return (← readModuleDataParts (#[first] ++ more)).map (·.1)

end CompareBuilds

def main (args : List String) : IO UInt32 := do
  let [one, other] := args | throw (IO.userError "the directories of two builds")
  let mut all := 0
  for line in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    if line.isEmpty then continue
    let module := line.toName
    let (files, others) := (← CompareBuilds.read one module, ← CompareBuilds.read other module)
    if files.size != others.size then IO.println s!"differs\t{module}\t{module}\thow many files it has"
    for file in files, another in others, i in [1:4] do
      let isLast := i == files.size
      let declarations ← CompareBuilds.compare module file another isLast
      if isLast then all := all + declarations
  IO.println s!"compared\t{all}"
  return 0
