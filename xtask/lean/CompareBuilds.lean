import Lean

/-!
# Whether two builds of the same modules say the same (spec 005 FR11)

`cargo xtask compare-builds` runs this program with the directories of two builds as its arguments, and with modules on standard
input, one per line. It compares every declaration of theirs: names, universe parameters, types and values with the names of
their binders, and what makes up an inductive type. The proof of a theorem may be another one. A module that begins with
`module` has its declarations in several files, and all of them are compared.

It prints one line per fact, with tabs between the fields:

* `differs  <module>  <name>  <what>` for a declaration that is another one, and for a module that is, with its own name;
* `compared  <declarations>  <theorems with another proof>`, once, at the end.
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

/-- The declarations of a file: as its list has them, and as its tree of names does. -/
def declarations (data : ModuleData) : Array (Array ConstantInfo) :=
  let ofTree := data.constTrie?.map fun tree => tree.foldlM (m := Id) (fun all _ info => pure (all.push info)) #[]
  #[data.constants, Id.run (ofTree.getD #[])]

/-- How many declarations a file of a module has, and how many of them are theorems with another proof; what differs is printed. -/
def compare (module : Name) (one other : ModuleData) : IO (Nat × Nat) := do
  let imports := fun (data : ModuleData) => data.imports.map fun i => (i.module, i.importAll, i.isExported, i.isMeta)
  let mut differ : Array (Name × String) :=
    if one.isModule != other.isModule || imports one != imports other then #[(module, "what it imports")] else #[]
  let mut proofs := 0
  for infos in declarations one, those in declarations other do
    let mut others : Std.HashMap Name ConstantInfo := {}
    for info in those do others := others.insert info.name info
    proofs := 0
    for info in infos do
      if let some another := others[info.name]? then
        others := others.erase info.name
        if let some what := difference? info another then differ := differ.push (info.name, what)
        if isAnotherProof info another then proofs := proofs + 1
      else differ := differ.push (info.name, "it is only in the first build")
    for (name, _) in others do differ := differ.push (name, "it is only in the second build")
  let mut told : NameSet := {}
  for (name, what) in differ do
    unless told.contains name do IO.println ("\t".intercalate ["differs", module.toString, name.toString, what])
    told := told.insert name
  return (one.constants.size, proofs)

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
  let mut proofs := 0
  for line in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    if line.isEmpty then continue
    let module := line.toName
    let (files, others) := (← CompareBuilds.read one module, ← CompareBuilds.read other module)
    if files.size != others.size then IO.println s!"differs\t{module}\t{module}\thow many files it has"
    for file in files, another in others, i in [1:4] do
      let (more, otherProofs) ← CompareBuilds.compare module file another
      -- The last file has everything that the others have.
      if i == files.size then
        all := all + more
        proofs := proofs + otherProofs
  IO.println s!"compared\t{all}\t{proofs}"
  return 0
